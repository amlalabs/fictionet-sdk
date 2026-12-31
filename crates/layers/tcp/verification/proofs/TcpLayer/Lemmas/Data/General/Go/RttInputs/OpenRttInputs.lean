import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpLayer.Lemmas.Data.Rfc.HandshakeKept
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.PathRetry.Frame
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Handshake.Arrive.Base.ArriveTransportGroup
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Env
import TcpLayer.Lemmas.Recoverable.Tags
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopCloseArriveAckSpec (ackRttSample)
open TcpLayerTopDataProcBurst (ReceiveRttWitness)
open TcpLayerPathRetry (RowPathRetry)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoRttInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Witnesses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

variable {M Bf Rn Rw Ow : Type}

/-- The old log's entries are no later than the row's clock (the host's times, `clock_inv`). -/
theorem entries_time_le_now {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hnow : c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) :
    ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hnow]; omega
  exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc
    (by rw [hcs_nm]; simp)

end Witnesses

section Once

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`hecho` of `once_rtt_open`** (RFC 7323 section 4.1): on an advancing ACK with
Timestamps in use, an ACK whose first TSecr echoes the first TSval of a segment other
than a reset this end sent less than 2^31 ms before (`TsEchoRecent`) is sampled by the run:
that TSval is the clock at its send (`sent_tsval_clock`), so the run's `tx_tsval() - TSecr`
is the time since, below 2^31 (`arrive.rs` `sample`). -/
theorem echo_rtt_open {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {lwE : PoolProofs.Lawful eR eM} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {ack : U64} {tv : U32} {reopened : Bool} {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) reopened staleOffer handedOff cookie)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (decode : SegRel sg x.seg) (clock : x.t = c.now.val)
    (offset : TsMay c → c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (ports : ∀ y ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received t => some (t.seg.header.dstPort, t.seg.header.srcPort)
        | _ => none),
      y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (hadv : c.send.una.val < ack.val) :
    tsOkNow inc.agreed inc.proto = true →
      TsEchoRecent (entries inc.log ++ [.received x m]) (entries inc.log).length →
      ∃ r, rttOf lwE c sg.stamps ack tv = some r := by
  intro negotiated echo
  have enabled : c.agreed.stamps = .On := by
    cases hst : c.agreed.stamps with
    | On => rfl
    | Off => rw [tsNow] at negotiated; simp [rxTsOn, hst] at negotiated
  obtain ⟨x', m', hj, q, hq, k, s, n, hkj, hk, hsrst, hle, hage, v, hv, hecho⟩ := echo
  have same : x' = x := by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
    exact hj.1.symm
  rw [same] at hq hle hage
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [List.getElem?_append_left hkj] at hk
  cases hstamps : sg.stamps with
  | none =>
    have := decode.stamps
    rw [hstamps, hq] at this
    simp at this
  | some pr =>
    obtain ⟨value, echoed⟩ := pr
    have head : (UInt32.ofNat value.val, UInt32.ofNat echoed.val) = q := by
      have := decode.stamps
      rw [hstamps, hq] at this
      simpa using this
    -- the echoed TSval is the clock at the send of `s`
    have sentClock := sent_tsval_clock htr hk hsrst (List.mem_of_head? hv)
    -- `s` has the connection's ports
    have sentPorts : (s.seg.header.srcPort, s.seg.header.dstPort) =
        (x.seg.header.dstPort, x.seg.header.srcPort) := by
      apply ports
      have hent : Entry.sent s n ∈ entries inc.log := List.mem_of_getElem? hk
      rw [List.mem_filterMap]
      refine ⟨.sent s, ?_, rfl⟩
      show Event.sent s ∈ (entries inc.log).filterMap Entry.event?
      rw [List.mem_filterMap]
      exact ⟨_, hent, rfl⟩
    obtain ⟨srcEq, dstEq⟩ := Prod.mk.inj sentPorts
    rw [srcEq, dstEq] at sentClock
    -- the run's TSval is the clock now
    obtain ⟨native, nativeRun, nativeClock⟩ := TcpLayerTopCloseSpec.tx_tsval_spec iR iM eR eM c
    rw [tsval] at nativeRun
    obtain rfl := Result.ok_injective nativeRun
    have period : UScalar.size UScalarTy.U32 = 4294967296 := by
      rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
      rfl
    have tvBound : tv.val < 4294967296 := tv.hBounds
    have echoBound : echoed.val < 4294967296 := echoed.hBounds
    have nowNat : tv.val = (c.now.val + c.send_cold.ts_offset.val) % 4294967296 := by
      have h := congrArg UInt32.toNat nativeClock
      rw [UInt32.toNat_ofNat_of_lt' tvBound, UInt32.toNat_add, UInt32.toNat_ofNat',
        UInt32.toNat_ofNat'] at h
      rw [h2] at h
      rw [Nat.add_mod c.now.val c.send_cold.ts_offset.val]
      exact h
    have echoNat : echoed.val =
        (tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort + s.t) % 4294967296 := by
      have h1 : v.1 = q.2 := hecho
      rw [← head] at h1
      rw [sentClock] at h1
      have h := congrArg UInt32.toNat h1
      simp only [LocalConfig.tsValue, tcpLocalConfigOf, Nat.zero_add, id_eq,
        UInt32.toNat_ofNat'] at h
      rw [h2] at h
      omega
    have age : (core.num.U32.wrapping_sub tv echoed).val < 2147483648 := by
      rw [core.num.U32.wrapping_sub_val_eq, period, nowNat, echoNat, offset (Or.inl enabled), ← clock]
      omega
    rw [rttOf_of_advancing hadv]
    unfold ackRttSample
    cases TcpLayerTopCloseArriveAckSpec.ownSentAt eR eM c c.incarnation.send.una ack with
    | some sentAt => exact ⟨_, rfl⟩
    | none =>
      simp only [enabled, hstamps, age, ↓reduceIte]
      exact ⟨_, rfl⟩

#print axioms echo_rtt_open

/-- **`honce` of `adv_reaction_rest_open`** for the run's own sample `rttOf c sg.stamps ack tv`,
from the row's invariants and its log alone: `once_rtt_open` with `hsample` from `karn_sample_of_covered` and `hecho` from
`echo_rtt_open`. -/
theorem honce_open {rb : Usize} {key : Std.Array U8 32#usize} {net : Network}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {ack : U64} {tv : U32} {reopened : Bool} {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (four : HasFourTuple c.state)
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) reopened staleOffer handedOff cookie)
    (tsNow : tsOkNow inc.agreed inc.proto = rxTsOn c)
    (tsAfter : tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto)
    (hU : (sndState inc.agreed inc.proto).una = UInt32.ofNat c.send.una.val)
    (hN : (sndState inc.agreed inc.proto).nxt = UInt32.ofNat c.send.max.val)
    (hle : c.send.una.val ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val < 2147483648)
    (hadv : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (postUna : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (htime : ∀ e ∈ entries inc.log, e.time ≤ c.now.val)
    (decode : SegRel sg x.seg) (clock : x.t = c.now.val)
    (offset : TsMay c → c.send_cold.ts_offset.val =
      tcpTsOffset key net x.seg.header.dstPort x.seg.header.srcPort % 4294967296)
    (ports : ∀ y ∈ inc.proto.filterMap (fun ev => match ev with
        | .sent t => some (t.seg.header.srcPort, t.seg.header.dstPort)
        | .received t => some (t.seg.header.dstPort, t.seg.header.srcPort)
        | _ => none),
      y = (x.seg.header.dstPort, x.seg.header.srcPort))
    (tsval : conn.Conn.tx_tsval iR iM eR eM c = ok tv) :
    ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      (inc.own.any Ev.isRebuilt = false ∨ s.seg.header.flags.syn = false) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧ outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf lwE c sg.stamps ack tv = some r :=
  once_rtt_open hm hrec four tsNow tsAfter hU hN hle flight hadv ackMax postUna
    (karn_sample_of_covered hm four hadv htime)
    (echo_rtt_open (iR := iR) (iM := iM) (eR := eR) (eM := eM) (m := m) htr tsNow decode clock
      offset ports tsval hadv)

#print axioms honce_open

end Once

section Users

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## The users -/

variable {M Bf Rn Rw Ow : Type}

/-- The row's TSval offset is the one the RFC clock gives its connection
(`RowsInv.ts_offset_sync`), read at the pair's network and ports. -/
theorem ts_offset_of_pair {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network} {dp sp : UInt16}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (four : HasFourTuple c.state) (hpair : endsToPair c.ends = inc.pair)
    (hnet : network inc.pair = some net)
    (hdp : dp = inc.pair.localSocket.port) (hsp : sp = inc.pair.remoteSocket.port) :
    TsMay c → c.send_cold.ts_offset.val = tcpTsOffset key net dp sp % 4294967296 := by
  intro may
  have hoff := hRows.ts_offset_sync at_ c hslot four may
  dsimp only at hoff
  have hinfo := TcpLayerTopCloseHelpers.network_of_endsToPair hpair
  have hnet_eq : net = (match c.ends.network with
      | .V4 l r => TcpProtoSpec.Network.ipv4 l.bv r.bv
      | .V6 l r => TcpProtoSpec.Network.ipv6 l.bv r.bv) := by
    rw [hinfo.network_eq] at hnet; exact Option.some.inj hnet.symm
  rw [hdp, hsp, hinfo.local_port, hinfo.remote_port, hnet_eq]
  exact hoff

#print axioms ts_offset_of_pair

/-- An ACK the open row's check passes (`arrive_ack_with` answers `Go`) is at most SND.MAX. -/
theorem open_ack_le {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM} {c c2 : conn.Conn B E}
    {a : Agreed} {p : List Event} {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (env : OpenEnv deviceMtu lwB lwE c a p rs)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) : ack.val ≤ c.send.max.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step', c2', hstep', hlift', hout, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  by_contra hr
  cases (hout (fun h => hr h.high)).1

/-- **The timestamp witness on an open row** (ESTABLISHED for `goStep_adv`, CLOSING
and LAST-ACK for `CloseGoInputs`) of the decision's sample `sampOf`, from the run's ACK
check (`arrive_ack_with` answers `Go`). -/
theorem open_ts_sample {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) :
    ∀ sample, sampOf (runsLaw laws) c sg.stamps ack tv = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bytes arv .process ceHon queued
        (sampOf (runsLaw laws) c sg.stamps ack tv)) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2 := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  exact ts_inputs_core (config.receive_bytes (slotRecordId at_ c)) key net hmatch0 four env.iss_lo env.iss_le_una
    env.una_le_max env.max_lim env.flight_le env.ts_now hseg
    (fun x same _ => (HandshakeKept.of_no_syn (by
      rw [show x.seg = arv.segment from congrArg (·.segment) same]; exact hsyn)).stamps) hrst hack
    (ts_offset_of_pair hRows hslot four (hmatch0.pair_eq four) hnet hdst hsrc)
    hlift (fun _ => open_ack_le env hgo hlift) htv
    (openRx c c.now.val bytes arv .process ceHon queued _) rfl rfl

#print axioms open_ts_sample

/-- **The RTT witness on an open row** of the receive's reaction `rttOf`, from the run's ACK
check, the row's packet table and its path retry. -/
theorem open_rtt_witness {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64} {tv : U32}
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (retry : HasFourTuple c.state → RowPathRetry (runsLaw laws) c inc.agreed (entries inc.log))
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment) (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (bytes : Bytes) (ceHon : Bool) (queued : List UInt32) :
    ∀ r, rttOf (runsLaw laws) c sg.stamps ack tv = some r →
      ReceiveRttWitness inc.agreed (entries inc.log) (openRx c c.now.val bytes arv .process ceHon queued
        (sampOf (runsLaw laws) c sg.stamps ack tv)) r := by
  have four : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  exact rtt_witness_core hmatch0 four env.flight.planning.bounds (retry four) env.iss_lo
    env.iss_le_una env.una_le_max env.max_lim env.flight_le env.ts_now hseg hack hlift
    (fun _ => open_ack_le env hgo hlift) (openRx c c.now.val bytes arv .process ceHon queued _)
    rfl rfl rfl rfl

#print axioms open_rtt_witness

/-- **The RTT inputs on the SYN-RECEIVED row after its clock step**
(`SynRecvGoInputs`): `samp := sampOf c sg.stamps ack tv` and `optRtt :=
rttOf c sg.stamps ack tv` for `c := { row with now := eff }`, the ACK in
range as `SynRecvGoInputs`' ACK premise states it. -/
theorem synRecv_rtt_inputs {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {arv : Arrival} {sg : arrive.Seg} {ack : U64} {tv : U32}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s at_ row)
    (retry : RowPathRetry (runsLaw laws) row inc.agreed (entries inc.log))
    (hm1 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row)
      ({ row with now := eff } : conn.Conn Bf Rn) inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws)
      ({ row with now := eff } : conn.Conn Bf Rn) inc.agreed inc.proto rs)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (kept : ∀ x : Rx, x.arrival = arv → x.d.action = .process →
      tsOkNow inc.agreed (inc.proto ++ [.received x]) = tsOkNow inc.agreed inc.proto)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hlift : seq.lift_seq row.send.una sg.ack = ok ack)
    (hle : ack.val ≤ row.send.max.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst ({ row with now := eff } : conn.Conn Bf Rn) = ok tv) :
    let c : conn.Conn Bf Rn := { row with now := eff }
    ∀ x : Rx, x.arrival = arv → x.d.action = .process → x.t = eff.val →
      x.d.rttSampleTicks = sampOf (runsLaw laws) c sg.stamps ack tv →
      (∀ sample, sampOf (runsLaw laws) c sg.stamps ack tv = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort eff.val - v.2) ∧
      (∀ r, rttOf (runsLaw laws) c sg.stamps ack tv = some r →
        ReceiveRttWitness inc.agreed (entries inc.log) x r) := by
  intro c
  have fourRow : HasFourTuple row.state := by
    have h : row.state = .SynReceived := env.state
    rw [h]; trivial
  have four : HasFourTuple c.state := fourRow
  have offset : TsMay c → c.send_cold.ts_offset.val =
      tcpTsOffset key net arv.segment.header.dstPort arv.segment.header.srcPort % 4294967296 :=
    ts_offset_of_pair (c := row) hRows hslot fourRow (hm1.pair_eq four) hnet hdst hsrc
  intro x same taken clock ticks
  have unaMax := Nat.le_trans env.send_una_nxt env.send_nxt_max
  exact ⟨ts_inputs_core (config.receive_bytes (slotRecordId at_ row)) key net hm1 four env.send_cycle env.send_iss_una unaMax
      env.send_max_lim env.send_span env.ts_now hseg kept hrst hack offset hlift (fun _ => hle) htv x
      same taken,
    rtt_witness_core hm1 four (hRows.slot_wf at_ row hslot).planning.bounds
      (retry.of_row rfl rfl rfl rfl rfl) env.send_cycle env.send_iss_una unaMax env.send_max_lim
      env.send_span env.ts_now hseg hack hlift (fun _ => hle) x same taken clock ticks⟩

#print axioms synRecv_rtt_inputs

end Users
end TcpLayerTopDataGeneralGoRttInputs
