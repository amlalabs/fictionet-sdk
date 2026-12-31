import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.RelOnTime
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.SndStateSnocRx
import TcpLayer.Lemmas.Recoverable.Ports
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # A record's log ends with a `toListen` arrival: the ended log's facts

The SYN-RECEIVED log with the arrival that sends the row back to LISTEN or
TIME-WAIT (`RxAction.toListen`, RFC 9293 §3.10.7.4 second and fourth checks,
RFC 6191) is a correct log for its pair, meets the endpoint rules with no
obligation pending, and keeps its SYNs' window-scale agreement:

* `noPendingEndpointObligations_snoc_toListen`: no obligation is pending after
  the arrival (as `noPendingEndpointObligations_snoc_nonProcessReply`, for
  an arrival that is neither processed nor a reset).
* `endNext_inc1`: `EndNextStep`'s facts about the ended log (`inc1_ok`,
  `inc1_closed`, `inc1_syns_ws`), from the invariant before the arrival.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopHandshakeSynRecvEndNextDefs TcpLayerTopHandshakeSynRecvToListen
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx TcpLayerTopDataRelOnTime

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEndNextArrive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerArrive (ofNat32 ok_inj lt32_nat)

private theorem outstanding_lt32_una_false (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) (hlt : lt32 y st.una = true) : False := by
  unfold outstanding inRange32 at hout
  simp only [Bool.and_eq_true, Option.any_eq_true] at hout
  have hf := hflt hout.1
  obtain ⟨d, hd, hdlt⟩ := hout.2
  have hy : y.toNat < 4294967296 := y.toBitVec.isLt
  have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
  simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
    SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
    and_self, ↓reduceIte, Option.some.injEq] at hd
  rw [lt32_nat] at hlt
  simp only [decide_eq_true_eq] at hdlt hlt
  omega

/-- No obligation is pending after an arrival that is neither processed nor a
reset (as `noPendingEndpointObligations_snoc_nonProcessReply`). -/
theorem noPendingEndpointObligations_snoc_toListen {cookie : Bool} {Message : Type}
    (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message)) (reopened : Bool)
    (x : Rx) (m : RecvMore) (hne : x.d.action ≠ .process) (hne_rst : x.d.action ≠ .reset)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie)) :
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) := by
  have hnr : (Entry.received x m : Entry Message).isReaction = false := rfl
  rcases hnp with ⟨h1, h2, h3, h4, h5, h6, h6p, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      have := h1 i x' m' hi hact; simp; omega
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne_rst
  · intro i t c hi hc
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    have := h2 i t c hi hc; simp; omega
  · intro i x' m' hi hact
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      dsimp only
      rw [take_snoc_of_le (Nat.le_of_lt hlt)]
      intro hest hfin uOff hu hlt_u hup
      obtain ⟨k, t, n, hik, hkr, hk, hn⟩ := h3 i x' m' hi hact hest hfin uOff hu hlt_u hup
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, n, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hn⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact absurd hact hne
  · intro i t e hi hs hinf hrep
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinf hrep
    have := h4 i t e hi hs hinf hrep; simp; omega
  · intro i t hi hlive hph
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hlive hph ⊢
    obtain ⟨ha, hb⟩ := h5 i t hi hlive hph
    exact ⟨by simp; omega, fun hq => by have := hb hq; simp; omega⟩
  · intro i t hi y heo r2 hr2 hreach hpa
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at heo hr2 hreach hpa
    have := h6 i t hi y heo r2 hr2 hreach hpa; simp; omega
  · intro i t hi r2 hr2 hreach hpa
    have hlt : i < tr.length := hi.expired.elim
      (fun hi => (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1)
      fun hi => (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [probeTimedOut_append hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hr2 hpa
    rw [take_snoc_of_le (Nat.succ_le_of_lt hlt)] at hreach
    have := h6p i t hi r2 hr2 hreach hpa; simp; omega
  · intro i t y hi hnone
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hnone ⊢
    obtain ⟨k, t', c, hik, hkr, hk, hss⟩ := h7 i t y hi hnone
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hss⟩
  · intro i x' m' hi hrep
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hi
    have hle : i ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · rw [getElem?_snoc_lt hlt] at hi
      rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hrep
      obtain ⟨k, t, c, hik, hkr, hk, hcw⟩ := h8 i x' m' hi hrep
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
      exact ⟨k, t, c, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
        by rw [getElem?_snoc_lt hkl]; exact hk, hcw⟩
    · subst heq; simp at hi; obtain ⟨rfl, rfl⟩ := hi
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hrep
      have noAck : acksNew a (proj tr) x = false := by
        unfold acksNew
        rw [TcpLayerTopHandshakeSynRecvSndState.sndState_snoc_rx_nonProcess a (proj tr) x hne]
        exact TcpProtoSpec.SendStream.lt32_self _
      unfold repairs at hrep
      cases active : (lossEpisode a tr).1 <;> simp [active, noAck] at hrep
  · intro i t y hi
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    dsimp only
    intro hcond
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hcond ⊢
    obtain ⟨k, t', c, pc, hik, hkr, hk, hpc, h1', h2', h3', h4'⟩ := h9 i t y hi hcond
    have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr i hlt)
    exact ⟨k, t', c, pc, hik, by rw [reactionEnd_snoc_nonReaction tr _ i hlt hnr]; exact hkr,
      by rw [getElem?_snoc_lt hkl]; exact hk, hpc, h1', h2', h3', h4'⟩
  · intro i j s n x' m' hij hi hj hck hss hso hout hsample
    obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hj
    have hlej : j ≤ tr.length := by simp at hlen; omega
    rcases Nat.lt_or_eq_of_le hlej with hltj | heqj
    · rw [getElem?_snoc_lt (by omega)] at hi
      rw [getElem?_snoc_lt hltj] at hj
      rw [take_snoc_of_le (by omega)] at hss
      rw [take_snoc_of_le (Nat.le_of_lt hltj)] at hso hout
      rw [take_snoc_of_le (by omega)] at hout
      have sampled := (rttSamplingPossible_append a tr [_] i j hltj).mp hsample
      obtain ⟨k, hik, hkr, t, r, hk⟩ := h10 i j s n x' m' hij hi hj hck hss hso hout sampled
      have hkl : k < tr.length := Nat.lt_of_lt_of_le hkr (reactionEnd_le_length tr j hltj)
      exact ⟨k, hik, by rw [reactionEnd_snoc_nonReaction tr _ j hltj hnr]; exact hkr,
        t, r, by rw [getElem?_snoc_lt hkl]; exact hk⟩
    · subst heqj; simp at hj; obtain ⟨rfl, rfl⟩ := hj
      rw [take_snoc_of_le (Nat.le_refl _), List.take_length] at hout
      have htake_full : (tr ++ [Entry.received x m]).take (tr.length + 1) = tr ++ [Entry.received x m] :=
        List.take_of_length_le (by simp)
      rw [htake_full, proj_snoc_received, TcpLayerTopHandshakeSynRecvSndState.sndState_snoc_rx_nonProcess a (proj tr) x hne] at hout
      obtain ⟨y, _, hout_y, hlt_y⟩ := hout
      exact False.elim (outstanding_lt32_una_false _ y hflt hout_y hlt_y)
  · intro i t hi hut
    have hlt : i < tr.length := by
      rcases hi with hi | hi <;>
        exact (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    have := h11 i t hi hut; simp; omega
  · intro i t hi hut
    have hlt := (lt_length_of_getElem?_snoc_ne hi (by intro heq; cases heq)).1
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hut
    obtain ⟨k, t', hk, hresp⟩ := h12 i t hi hut
    have hkl : k < tr.length := (List.getElem?_eq_some_iff.mp hk).1
    refine ⟨k, t', by rw [getElem?_snoc_lt hkl]; exact hk, ?_⟩
    rcases hresp with h1' | ⟨j, te, hji, hj, hr1, hr2⟩
    · exact Or.inl (by rw [inResponse_snoc_of_le tr _ i k (Nat.le_of_lt hkl)]; exact h1')
    · exact Or.inr ⟨j, te, hji, by rw [getElem?_snoc_lt (by omega)]; exact hj,
        by rw [inResponse_snoc_of_le tr _ j i (Nat.le_of_lt hlt)]; exact hr1,
        by rw [inResponse_snoc_of_le tr _ j k (Nat.le_of_lt hkl)]; exact hr2⟩

/-! ## `ValidTraceUntimed` and `EndpointTraceUntimed` for non-process open arrival -/

variable {M Bf Rn Rw Ow : Type}

/-- `EndNextStep`'s facts about the ended log: the SYN-RECEIVED log of a row
opened passively or reopened from TIME-WAIT, with the `toListen` arrival. -/
theorem endNext_inc1 {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {now : U64} {at_ : Usize} {row : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hclk : ClockInv mem laws config key cookieKey deviceMtu s l)
    (hslot : SlotSome mem s at_ row)
    (hst : row.state = .SynReceived)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hact : x.d.action = .toListen)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x)
    (hrecv : ∀ net, network inc.pair = some net →
      RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed inc.proto x) :
    (endInc inc x m).Ok (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key 0 tcpEndpointConfig
      (hostStaleOffer (toHostLog l) cs (slotRecordId at_ row) inc)
      (hostHandedOff (toHostLog l) cs (slotRecordId at_ row) inc) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries (endInc inc x m).log) inc.start.isReopened (cookie := inc.own.any Ev.isRebuilt) ∧
    (TcpProtoSpec.crossingSyns (endInc inc x m).proto = false →
      ∀ s1 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        ∀ s2 ∈ TcpProtoSpec.ourSyns (endInc inc x m).proto,
        s1.wsValues.isEmpty = s2.wsValues.isEmpty) := by
  set nm := slotRecordId at_ row with hnm_def
  have hne : x.d.action ≠ .process := by rw [hact]; intro h; cases h
  have hne_rst : x.d.action ≠ .reset := by rw [hact]; intro h; cases h
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnc : crossingSynAck inc.proto x = false := by
    apply crossingSynAck_false_of_tests
    unfold crossingSynAckTests
    split <;> simp [hact]
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; simp [rowPhase, hst]
  have hph_ne : phase inc.agreed inc.proto ≠ .start := by rw [hph]; intro h; cases h
  have hnow_le_t : s.clock.val ≤ x.t := by
    rw [hxt]
    show s.clock.val ≤ max (callTime now) ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).latest l)
    rw [← hclk.clock_eq]; exact Nat.le_max_right _ _
  have hent1 : entries (endInc inc x m).log = entries inc.log ++ [.received x m] := by
    show entries (inc.carried ++ (inc.own ++ [.entry (.received x m)])) =
      entries (inc.carried ++ inc.own) ++ [.received x m]
    rw [← List.append_assoc, entries_snoc_entry]
  have hproto1 : (endInc inc x m).proto = inc.proto ++ [.received x] := by
    show proj (entries (endInc inc x m).log) = proj (entries inc.log) ++ [.received x]
    rw [hent1, proj_snoc_received]
  have hflt : (sndState inc.agreed inc.proto).iss.isSome = true →
      ((sndState inc.agreed inc.proto).nxt - (sndState inc.agreed inc.proto).una).toNat ≤ 2147483648 := by
    intro hiss_some
    have hwf0 := (hRows.slot_wf at_ row hslot).connected hft
    have hiss_le : row.send.iss.val ≤ row.send.una.val := hwf0.iss_le_una
    have huna_le : row.send.una.val ≤ row.send.max.val := Nat.le_trans hwf0.una_le_next hwf0.next_le_max
    have hmax_le : row.send.max.val - row.send.una.val ≤ 1073741826 := span_of_room hwf0.send_room
    by_cases hlt : row.send.iss.val < row.send.max.val
    · have hs := hm.snd_sync hft hlt
      rw [hs.2.1, hs.2.2.1, UInt32.toNat_sub]
      simp only [ofNat32, Nat.reducePow]
      omega
    · have heq_im : row.send.max.val = row.send.iss.val := by omega
      have hnil := (hm.unsent_syn_no_syns hft heq_im).1
      have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      rw [hnone] at hiss_some; cases hiss_some
  have hinc_mem : inc ∈ cs nm := by rw [hcs_nm]; simp
  have hrec_nm := hR.1 nm hm.in_names
  obtain ⟨net, hnet, hown_ok, htr0⟩ := hrec_nm.incOk inc hinc_mem
  have htime_tr0 : ∀ y ∈ entries inc.log, y.time ≤ x.t := by
    intro y hy
    exact Nat.le_trans (inc_entries_time_le_of_host_le hR hclk.host_time_le hm.in_names inc hinc_mem y hy)
      hnow_le_t
  have hvalid0 : ValidTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 inc.agreed inc.proto :=
    htr0.valid_trace
  have htime_p : ∀ last0, inc.proto.getLast? = some last0 → last0.time ≤ x.t := by
    intro last0 hl0
    exact Nat.le_trans (inc_proto_time_le_of_host_le hR hclk.host_time_le hm.in_names inc hinc_mem last0
      (List.mem_of_getLast? hl0)) hnow_le_t
  have hports' : ConnectionPortsOk (inc.proto ++ [.received x]) := by
    have hp_mem := TcpLayerTopRecoverable.hostReads_entries_ports_localAddr hR hm.in_names inc hinc_mem
    unfold ConnectionPortsOk; dsimp only
    have hall : ∀ q ∈ (inc.proto ++ [Event.received x]).filterMap (fun (e : Event) => match e with
        | .sent s0 => some (s0.seg.header.srcPort, s0.seg.header.dstPort)
        | .received r0 => some (r0.seg.header.dstPort, r0.seg.header.srcPort)
        | _ => none), q = (inc.pair.localSocket.port, inc.pair.remoteSocket.port) := by
      intro q hq
      obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hq
      rcases List.mem_append.mp he with he | he
      · obtain ⟨en, hen, hev⟩ := List.mem_filterMap.mp he
        cases en with
        | sent s0 n0 =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.1 s0 n0 hen; rw [← hfe, h1.1, h1.2.1]
        | received r0 m0 =>
          simp [Entry.event?] at hev; subst hev
          simp only [Option.some.injEq] at hfe
          have h1 := hp_mem.2 r0 m0 hen; rw [← hfe, h1.1, h1.2.1]
        | wire w =>
          simp [Entry.event?] at hev; subst hev
          have hsh := htr0.1 (.wire w) hen
          cases w <;> simp at hsh hfe
        | user _ uc =>
          cases uc <;> simp [Entry.event?] at hev
          subst hev; simp at hfe
        | _ => simp [Entry.event?] at hev
      · simp only [List.mem_singleton] at he; subst he
        simp only [Option.some.injEq] at hfe
        rw [← hfe, hfits.1, hfits.2.1]
    intro a ha b hb; rw [hall a ha, hall b hb]
  have hss := hm.state_sync hft
  have hntw_p : timeWait inc.agreed inc.proto = false := by rw [hss.1, hst]
  have hnla_p : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    rw [hss.2.2.1, hss.2.2.2, hst]; simp
  have agreement := TcpLayerTopDataArriveRfcCore.agreedOk_snoc_nonProcess _ _ _ _ _ hne hnc
    (TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid0)
  have eventOk : EventOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu key) inc.agreed
      (inc.proto, .received x) :=
    ⟨agreement, hm.not_ended,
      (fun h => by rw [hm.not_awaiting_rst] at h; cases h),
      (fun h => by rw [hm.not_pending_abort] at h; cases h),
      (fun hla hfin => absurd hfin (by rw [hnla_p hla]; decide)),
      (fun h => by rw [hntw_p] at h; cases h),
      hrecv net hnet⟩
  have hvalid' := validTraceUntimed_snoc_received hvalid0 hports'
    (fun cap hc => by change none = some cap at hc; cases hc) htime_p eventOk
  have hloc_net : m.localAddress = net.localAddress := by
    rw [hfits.2.2]
    unfold network at hnet
    cases hla : inc.pair.localSocket.address <;> cases hra : inc.pair.remoteSocket.address <;>
      simp [hla, hra] at hnet
    · subst hnet; rfl
    · subst hnet; rfl
  have htr1 : EndpointTraceUntimed (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ row)) deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log ++ [.received x m]) inc.start.isReopened
      (hostStaleOffer (toHostLog l) cs nm inc) (hostHandedOff (toHostLog l) cs nm inc)
      (inc.own.any Ev.isRebuilt) :=
    endpointTraceUntimed_snoc_received (x := x) (m := m)
      (originalOffer := Or.inl (by
        change isTwSynDrop inc.agreed inc.proto x = false
        simp only [isTwSynDrop, hntw_p, Bool.false_and]))
      htr0 hm.no_pending_obl
      (fun
        | .inl ht => by
          change timeWait inc.agreed inc.proto = true at ht
          rw [hntw_p] at ht
          cases ht
        | .inr ⟨hp, _, _⟩ => absurd hp hph_ne)
      hchallenge hm.not_ended htime_tr0
      hvalid' hloc_net hretRoute hm.no_abort_call
      (fun hp _ => absurd hp hph_ne)
      (fun _ _ hp => absurd hp hne)
      (fun _ _ _ hi _ _ ⟨y, _, ho, hl⟩ => by
        rw [TcpLayerTopHandshakeSynRecvSndState.sndState_snoc_rx_nonProcess _ _ _ hne] at hl
        exact False.elim (outstanding_lt32_una_false _ y hflt (by have h := ho _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hl))
      (fun _ _ _ _ _ _ _ _ _ _ hi _ _ ⟨y, _, ho, hl⟩ => by
        rw [TcpLayerTopHandshakeSynRecvSndState.sndState_snoc_rx_nonProcess _ _ _ hne] at hl
        exact False.elim (outstanding_lt32_una_false _ y hflt (by have h := ho _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hl))
  have hnp1 := noPendingEndpointObligations_snoc_toListen tcpEndpointConfig inc.agreed (entries inc.log)
    inc.start.isReopened x m hne hne_rst hflt hm.no_pending_obl
  refine ⟨⟨net, hnet, fun e0 he0 => ?_, by rw [hent1]; exact htr1.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm⟩,
    by rw [hent1]; exact (by exact_flag hnp1), ?_⟩
  · simp only [endInc, List.mem_append, List.mem_singleton] at he0
    rcases he0 with he0 | rfl
    · exact hown_ok e0 he0
    · trivial
  · rw [hproto1, TcpLayerTopDataArriveRfcCore.crossingSyns_snoc_nonProcess _ _ hne, ourSyns_snoc_received]
    exact hRows.all_syns_ws _ hm.in_names inc hinc_mem

end TcpLayerTopHandshakeSynRecvEndNextArrive
