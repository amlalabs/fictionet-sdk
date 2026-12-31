import TcpLayer.Lemmas.Handshake.DeviceMms
import TcpSegment
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Agree
import TcpLayer.Lemmas.Cookie.KeptAlike

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeListenSynTrace

open TcpLayerScoreboard (ok_inj bind_ok_inv)

/-! ## Pure list / prefix / `Follows` / `HostReads` lemmas for `Listen + SYN` -/

theorem entries_append_ev {M : Type} (a b : List (Ev M)) :
    entries (a ++ b) = entries a ++ entries b := by
  induction a with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [entries, ih]

theorem proj_append_entry {M : Type} (a b : List (Entry M)) :
    proj (a ++ b) = proj a ++ proj b := by
  unfold proj; rw [List.filterMap_append]

/-- Accepting the SYN gives the previously quiet listener its first protocol event. -/
theorem proto_accept_listen_syn {M : Type} (inc : Inc M) (pair : Lookup.Pair AddressesRoutes.Address)
    (agreed : Agreed) (rx : Rx) (more : RecvMore) (quiet : inc.proto = []) :
    ({ inc with pair := pair, agreed := agreed, own := inc.own ++ [.entry (.received rx more)] } :
      Inc M).proto = [.received rx] := by
  show proj (entries (inc.carried ++ (inc.own ++ [.entry (.received rx more)]))) = _
  rw [← List.append_assoc, entries_append_ev, proj_append_entry]
  change inc.proto ++ [.received rx] = [.received rx]
  rw [quiet, List.nil_append]

theorem proj_entries_take_nil {M : Type} {xs : List (Ev M)} (h : proj (entries xs) = [])
    (k : Nat) : proj (entries (xs.take k)) = [] := by
  have hsp : xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
  rw [hsp, entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at h
  exact h.1

theorem listenCarried_of_empty_protocol {M : Type} (a : Agreed) (l : List (Ev M))
    (empty : proj (entries l) = []) : listenCarried a l = l := by
  have start : phase a (proj (entries l)) = .start := by rw [empty]; rfl
  simp [listenCarried, Uniq.startPrefix_of_phase_start a l start]

theorem proj_take_nil {M : Type} {tr : List (Entry M)} (h : proj tr = []) (k : Nat) :
    proj (tr.take k) = [] := by
  have hsp : tr = tr.take k ++ tr.drop k := (List.take_append_drop k tr).symm
  rw [hsp, proj_append_entry, List.append_eq_nil_iff] at h
  exact h.1

theorem inc_start_fresh_or_listen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {log : List (Tagged M)} {init : List (Inc M)} {inc : Inc M}
    {staleOffer : Inc M → Nat → List (Option Bool)} {handedOff : Inc M → Bool}
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [inc]) staleOffer handedOff)
    (hproto : inc.proto = []) :
    inc.start = .fresh ∨ inc.start = .listen := by
  obtain ⟨first, linked, _⟩ := hrec
  cases init with
  | nil =>
    obtain ⟨c, rest, eq, start, _⟩ := first
    simp only [List.nil_append, List.cons.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    exact Or.inl start
  | cons a rest =>
    have walk (a : Inc M) (rest : List (Inc M)) (before : Option (Conn M))
        (chain : Linked before (((a :: rest) ++ [inc]).map Inc.toConn)) :
        inc.start = .fresh ∨ inc.start = .listen := by
      induction rest generalizing a before with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at chain
        have follows := chain.1.2.2
        cases start : inc.start with
        | fresh => exact Or.inl rfl
        | listen => exact Or.inr rfl
        | reopened =>
          rw [show inc.toConn.start = .reopened from start] at follows
          obtain ⟨_, syn, more, _, ⟨_, carried⟩⟩ := follows
          have nonempty : inc.proto ≠ [] := by
            rw [Conn.proto_eq, Conn.log_eq, carried, Uniq.entries_append, Uniq.proj_append, reopenCarried_proj]
            simp [Entry.event?]
          exact (nonempty hproto).elim
        | resumed r =>
          simp only [show inc.toConn.start = .resumed r from start] at follows
      | cons b rest ih =>
        simp only [List.cons_append, List.map_cons, Linked] at chain
        exact ih b (some a.toConn) chain.2
    exact walk a rest none linked

/-! ## `hostReads_snoc_listen_syn` -/

theorem linked_congr_last_listen {M : Type} (before : Option (Conn M))
    (init : List (Conn M)) (c c' : Conn M)
    (hst : c'.start = c.start) (hcar : c'.carried = c.carried)
    (hfl : c.start = .fresh ∨ c.start = .listen)
    (h : Linked before (init ++ [c])) :
    Linked before (init ++ [c']) := by
  induction init generalizing before with
  | nil => simp [Linked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, Linked] at h ⊢
      refine ⟨?_, trivial⟩
      obtain ⟨he, hns, hm⟩ := h.1
      refine ⟨he, ?_, ?_⟩
      · rw [hst]
        exact hns
      rcases hfl with hs | hs <;> (rw [hst, hs]; rw [hs] at hm; exact hcar.trans hm)
    | cons b ds =>
      simp only [List.cons_append, Linked] at h ⊢
      exact ⟨h.1, ih (some a) h.2⟩

theorem pairsLinked_congr_last_listen {M : Type}
    (init : List (Inc M)) (c c' : Inc M)
    (hfl : c'.start = .listen ∨ c'.start = .fresh) (hne : c'.own ≠ [])
    (h : PairsLinked (init ++ [c])) :
    PairsLinked (init ++ [c']) := by
  induction init with
  | nil => simp [PairsLinked]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, PairsLinked] at h ⊢
      exact ⟨Or.inr ⟨hfl, hne⟩, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, PairsLinked] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem incReopens_congr_last_listen {Secret M : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    (init : List (Inc M)) (c c' : Inc M)
    (hfl : c.start = .fresh ∨ c.start = .listen)
    (hst : c'.start = c.start)
    (h : IncReopens cfgOf secret tolPpm (init ++ [c])) :
    IncReopens cfgOf secret tolPpm (init ++ [c']) := by
  have hnr : c'.start ≠ .reopened := by rw [hst]; rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hns : c.start.isResumed = false := by rcases hfl with h1 | h1 <;> rw [h1] <;> decide
  have hns' : c'.start.isResumed = false := by rw [hst]; exact hns
  induction init with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IncReopens] at h ⊢
      exact ⟨fun hre => absurd hre hnr, trivial⟩
    | cons b ds =>
      simp only [List.cons_append, IncReopens] at h ⊢
      refine ⟨fun hre net hnet => ?_, ih h.2⟩
      have h0 := h.1 hre net hnet
      have hres : resumedOwn ((ds ++ [c']).map Inc.toConn) = resumedOwn ((ds ++ [c]).map Inc.toConn) := by
        cases ds with
        | nil => simp [resumedOwn, Inc.toConn, hns, hns']
        | cons d ds0 => rfl
      rw [hres]
      exact h0

theorem listen_proto_take_nil {M : Type} (inc : Inc M) (empty : inc.proto = [])
    (k : Nat) : proj (entries (inc.carried ++ inc.own.take k)) = [] := by
  have parts : proj (entries inc.carried) = [] ∧ proj (entries inc.own) = [] := by
    unfold Conn.proto Conn.log at empty
    rwa [entries_append_ev, proj_append_entry, List.append_eq_nil_iff] at empty
  rw [entries_append_ev, proj_append_entry, parts.1, proj_entries_take_nil parts.2]
  rfl

theorem evOk_congr_listen {mmsS : TcpProtoSpec.IpVersion → Nat} {M : Type} {cs1 cs2 : Nat → List (Inc M)} {pre : List (HostEv M)}
    {e : HostEv M}
    (hrec : ∀ n, recordAt cs1 pre n = recordAt cs2 pre n)
    (hts : ∀ n, tsForNewAt cs1 pre n = tsForNewAt cs2 pre n)
    (hard : ∀ n t passive, HardIcmpCloseOk cs1 pre n t passive → HardIcmpCloseOk cs2 pre n t passive)
    (hkept : TcpLayerCookie.KeptAlike cs1 cs2 pre)
    {dropSynFin : Bool} {ck : Option Cookie.Keyed} :
    EvOk mmsS cs1 pre e dropSynFin ck → EvOk mmsS cs2 pre e dropSynFin ck := by
  have hf : recordAt cs1 pre = recordAt cs2 pre := funext hrec
  have hheld : held cs1 pre = held cs2 pre := by unfold held; rw [hf]
  have hholds : Holds cs1 pre = Holds cs2 pre := by
    funext n w; cases w <;> simp [Holds, hf]
  cases e with
  | conn n x =>
    obtain ⟨pair, opened, event⟩ := x
    cases event with
    | entry entry =>
      cases entry with
      | received rx more => cases pair <;> simp only [EvOk, hheld, hholds, hts] <;> exact id
      | wire event =>
        cases event with
        | closed t cause =>
          cases cause with
          | hardIcmp passive => exact hard n t passive
          | _ => exact id
        | _ => exact id
      | _ => simp only [EvOk, hheld, hholds, hts]; exact id
    | _ => cases pair <;> simp only [EvOk, hheld, hholds, hts] <;> exact id
  | cookie t a diffserv r =>
    intro h
    unfold EvOk at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨h1, h2, h3, h4, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept.kept],
      by simpa only [hkept.service] using h8⟩
  | cookieHeld t a =>
    intro h
    unfold EvOk at h ⊢
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, by rwa [← hheld], by rwa [← hheld], by rwa [← hkept.kept], h7⟩
  | dropped t a why =>
    cases why with
    | mappedSyn =>
      intro h
      unfold EvOk at h ⊢
      rw [← hheld, ← hkept.kept]
      exact h
  | _ => simp only [EvOk, hheld, hholds, hts]; exact id

/-! ## Pure `TcpProtoSpec` lemmas for `Listen + SYN` (`EndpointTraceUntimed`, `NoPending`, `receiveState`) -/

theorem sendMss_of_decode (v : IpVersion) (seg : Segment) (mss : Option U16)
    (hsyn : seg.isSyn = true)
    (hoc : OptionChoice seg.mssValues (mss.map (·.val))) :
    SendMss v seg (match mss with | none => defaultSendMss v | some m => max m.val 48) := by
  refine ⟨hsyn, ?_⟩
  cases mss with
  | none =>
    dsimp only at hoc ⊢
    cases hvs : seg.mssValues with
    | nil => rfl
    | cons a rest => rw [hvs] at hoc; simp [OptionChoice] at hoc
  | some m =>
    dsimp only at hoc ⊢
    cases hvs : seg.mssValues with
    | nil => rw [hvs] at hoc; simp [OptionChoice] at hoc
    | cons a rest =>
      rw [hvs] at hoc
      have hoc' : m.val = a ∨ m.val ∈ rest := by simpa [OptionChoice] using hoc
      simp only [List.map_cons, List.mem_cons, List.mem_map]
      rcases hoc' with h | h
      · exact Or.inl (by rw [h]; rfl)
      · exact Or.inr ⟨m.val, h, rfl⟩

theorem optionChoice_tsVal_of_decode (seg : Segment)
    (ts : Option fictionet_proto_tcp.segment.Timestamps)
    (hoc : OptionChoice seg.tsValues (ts.map fun t => (UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val))) :
    OptionChoice (seg.tsValues.map Prod.fst) (ts.map fun t => UInt32.ofNat t.value.val) := by
  cases ts with
  | none =>
    cases hvs : seg.tsValues with
    | nil => simp [OptionChoice]
    | cons a rest => rw [hvs] at hoc; simp [OptionChoice] at hoc
  | some t =>
    cases hvs : seg.tsValues with
    | nil => rw [hvs] at hoc; simp [OptionChoice] at hoc
    | cons a rest =>
      rw [hvs] at hoc
      simp only [OptionChoice, Option.map_some, List.map_cons] at hoc ⊢
      exact List.mem_map.mpr ⟨(UInt32.ofNat t.value.val, UInt32.ofNat t.echo.val), hoc, rfl⟩

theorem receiveState_listen_syn (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hver : rx.d.verdict = .accept) (hq : rx.d.queued = [])
    (hsyn : rx.seg.header.flags.syn = true) (_hrst : rx.seg.header.flags.rst = false)
    (_hack : rx.seg.header.flags.ack = false) (hlen : rx.seg.data.length < 65536) :
    receiveState a [.received rx] =
      some { next := rx.seg.header.seq + 1, queued := [], fin := none, finDone := false } := by
  have htaken : rx.taken = true := by simp [Rx.taken, hact, hver]
  have hest : established a [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hlt_f : ∀ (len : Nat), len < 65536 →
      lt32 (rx.seg.header.seq + UInt32.ofNat (len + 1)) (rx.seg.header.seq + 1) = false := by
    intro len hlt
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    have hdiff : (rx.seg.header.seq + 1) - (rx.seg.header.seq + UInt32.ofNat (len + 1)) =
        0 - UInt32.ofNat len := by
      apply UInt32.toNat.inj
      simp only [UInt32.toNat_sub, UInt32.toNat_add, UInt32.toNat_ofNat]
      have hs := rx.seg.header.seq.toNat_lt
      have hu : UInt32.size = 4294967296 := rfl
      have hl1 : (UInt32.ofNat (len + 1)).toNat = len + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
      have hl0 : (UInt32.ofNat len).toNat = len := UInt32.toNat_ofNat_of_lt' (by omega)
      rw [hl1, hl0]
      omega
    rw [hdiff]
    cases len with
    | zero => decide
    | succ k =>
      have hsub : ((0 : UInt32) - UInt32.ofNat (k + 1)).toNat = 4294967296 - (k + 1) := by
        rw [UInt32.toNat_sub]
        have hu : UInt32.size = 4294967296 := rfl
        have h0 : (0 : UInt32).toNat = 0 := rfl
        have hk : (UInt32.ofNat (k + 1)).toNat = k + 1 := UInt32.toNat_ofNat_of_lt' (by omega)
        rw [h0, hk]; omega
      rw [hsub]; simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
  have hfin_done :
      (if rx.seg.header.flags.fin &&
          (receivePositions a [] rx).contains (rx.seg.header.seq + UInt32.ofNat (rx.seg.segLen - 1))
       then some (rx.seg.header.seq + UInt32.ofNat (rx.seg.segLen - 1))
       else none).any (fun f => lt32 f (rx.seg.header.seq + 1)) = false := by
    cases hf : rx.seg.header.flags.fin with
    | false => simp
    | true =>
      have hseglen : rx.seg.segLen - 1 = rx.seg.data.length + 1 := by
        unfold Segment.segLen; simp [hsyn, hf]
      split
      · simp only [Option.any_some, hseglen]
        exact hlt_f rx.seg.data.length hlen
      · rfl
  unfold receiveState withPrefix
  simp only [withPrefixAux, List.foldl_cons, List.foldl_nil, receiveStep, receiveArrival, htaken,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, List.nil_append, hest,
    show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false, Option.map_some, hq]
  rw [hfin_done]
  simp

theorem needsAck_listen_syn (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hver : rx.d.verdict = .accept) :
    needsAck a [] rx = false := by
  have htaken : rx.taken = true := by simp [Rx.taken, hact, hver]
  have hest : established a [.received rx] = false := by
    simp [established, sndState, withPrefix, withPrefixAux, sndStep, SndState.init]
  have hlt_self : lt32 (rx.seg.header.seq + 1) (rx.seg.header.seq + 1) = false := by
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    unfold TcpProtoSpec.Before.lt32
    simp
  unfold needsAck
  have hrs : receiveState a [] = none := rfl
  rw [hrs]
  simp only [htaken, Bool.true_and, receiveArrival, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.getD_none, List.nil_append, hest, show (ourFinSeq ([] : List Event)).isSome = false from rfl, Bool.and_false, Bool.or_false, Option.map_none, hlt_self]

theorem validTraceUntimed_listen_syn
    (receiveBytes : Usize) (key : Std.Array U8 32#usize)
    (net : TcpProtoSpec.Network) (a : Agreed) (rx : Rx)
    (hact : rx.d.action = .process) (hq : rx.d.queued = [])
    (hver : rx.d.verdict = .accept) (hinv : rx.d.invalidate = false)
    (hiw : rx.d.inWindow = true) (hrtt : rx.d.rttSampleTicks = none)
    (hre : rx.d.rstEcho = none) (hce : rx.d.ceHonored = false)
    (hsyn : rx.seg.header.flags.syn = true) (hrst : rx.seg.header.flags.rst = false)
    (hack : rx.seg.header.flags.ack = false)
    (hrec : Received net rx.bytes (.accept rx.seg))
    (hdisc : discardsSyn rx.arrival = false)
    (hloc_grp : net.localGroup = false)
    (hmss : SendMss net.version rx.seg a.sendMss)
    (hts_opt : OptionChoice (rx.seg.tsValues.map Prod.fst) rx.d.tsVal) :
    ValidTraceUntimed (tcpLocalConfigOf receiveBytes deviceMtu) key net 0 a [.received rx] := by
  have hmax : (tcpLocalConfigOf receiveBytes deviceMtu key).mmsR ≤ maxSegmentLen net := by
    exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).2.1
  have hip : fixedHeaderLen ≤ ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit ∧
      ((tcpLocalConfigOf receiveBytes deviceMtu key).pathVersion net.version).initialPathLimit ≤ maxSegmentLen net := by
    exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).2.2
  refine ⟨?_, ?_, hmax, ?_, hip.1, hip.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy; simp only [List.filterMap_cons, List.filterMap_nil, List.mem_singleton] at hx hy
    rw [hx, hy]
  · exact (TcpLayerDeviceMms.config_bounds receiveBytes deviceMtu key net).1
  · intro cap h; simp [tcpLocalConfigOf] at h
  · simp [TimesOk]
  · intro _ h; simp [txs, Event.tx?] at h
  · intro h; simp [ourSyns, txs, Event.tx?] at h
  · refine ⟨fun n => ?_, fun pe hpe => ?_⟩
    · cases n <;> simp [acksSpent, withPrefix, withPrefixAux, rxs, Event.rx?]
    · rcases pe with ⟨p, e⟩
      simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
      rcases hpe with ⟨rfl, rfl⟩; trivial
  · intro pe hpe
    rcases pe with ⟨p, e⟩
    simp only [withPrefix, withPrefixAux, List.mem_singleton, Prod.mk.injEq] at hpe
    rcases hpe with ⟨rfl, rfl⟩
    refine ⟨?_, rfl,
      fun h => by simp [awaitingRstClose, lastRxTx] at h,
      fun h => by simp [pendingAbort, withPrefix, withPrefixAux] at h,
      fun h => by simp [lastAck, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h,
      fun h => by simp [timeWait, ourFinSeq, peerFinSeq, receiveState, withPrefix, withPrefixAux, rxs, txs] at h, ?_⟩
    · refine ⟨fun ps hps => ?_, fun hhs => by simp [handshakeSeen, ourSyns, txs, Event.tx?] at hhs⟩
      have hps_eq : ps = rx := by
        simp [peerSyn, rxs, Event.rx?, Rx.taken, hact, hver, Segment.isSyn, hsyn, hrst] at hps
        exact hps.symm
      subst hps_eq; exact hmss
    · refine ⟨hrec, (by simp [hrst, hre]), ?_, ?_, ?_, ?_, ?_, ?_,
        (fun h => by rw [hce] at h; cases h),
        (fun _ => by simp [hiw, Segment.isSyn, hsyn, hrst]),
        (fun h => by simp [synced, phase, established, handshakeSeen, peerSyn, ourSyns, rxs, txs] at h)⟩
      · have hih : isHandshakeSyn [] rx = true := by
          simp [isHandshakeSyn, peerSyns, rxs, withPrefix, withPrefixAux, Segment.isInitialSyn,
            hsyn, hack, hrst, hact]
        simp [hih, hts_opt]
      · left
        simp [rxEffect, peerSyn, rxs, Segment.isSyn, hsyn, hrst, hact, hver]
      · simp [InvalidateOk, tsState, withPrefix, withPrefixAux, hinv]
      · unfold ReceiveQueueOk; split <;> simp [hq]
      · simp [RttmOk, hrtt]
      · have hnd : (discardsSyn rx.arrival || (rx.seg.header.flags.syn && net.localGroup)) = false := by
          simp [hdisc, hloc_grp]
        rw [hnd]; simp only [Bool.false_eq_true, ↓reduceIte]
        unfold ActionOk
        have hph : phase a [] = .start := rfl
        have hts : tsOkNow a [] = false := by simp [tsOkNow, handshakeSeen, peerSyn, rxs]
        have hre_t : rstEchoAccepted (tcpLocalConfigOf receiveBytes deviceMtu key) a [] rx = true := by
          simp [rstEchoAccepted, hph, hts, ourSyns, txs]
        rw [hre_t]
        simp [hph, hrst, hack, hsyn, hact, Segment.isInitialSyn]

theorem mem_prefixes_snoc {α : Type} {xs : List α} {x : α} {pe : List α × α}
    (h : pe ∈ prefixes (xs ++ [x])) :
    pe ∈ prefixes xs ∨ pe = (xs, x) := by
  have hp : prefixes (xs ++ [x]) = prefixes xs ++ [(xs, x)] := by
    have h1 := TcpLayerTopHandshakeUserTrace.prefixes_snoc xs x
    exact h1
  rw [hp, List.mem_append, List.mem_singleton] at h
  exact h

theorem prefixes_take_sub {α : Type} {xs : List α} {p : List α} {e : α}
    (h : (p, e) ∈ prefixes xs) :
    ∃ k < xs.length, p = xs.take k ∧ xs[k]? = some e := by
  have haux : ∀ (acc rest : List α), (p, e) ∈ prefixesAux acc rest →
      ∃ k < rest.length, p = acc ++ rest.take k ∧ rest[k]? = some e := by
    intro acc rest
    induction rest generalizing acc with
    | nil => simp [prefixesAux]
    | cons a rs ih =>
      simp only [prefixesAux, List.mem_cons]
      rintro (heq | hr)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨0, by simp, by simp, rfl⟩
      · obtain ⟨k, hk, hp, hget⟩ := ih (acc ++ [a]) hr
        exact ⟨k + 1, by simp; omega, by simpa [List.append_assoc] using hp, by simpa using hget⟩
  obtain ⟨k, hk, hp, hget⟩ := haux [] xs h
  exact ⟨k, hk, by simpa using hp, hget⟩

theorem recoveryRoundOk_of_noSend {M : Type} (a : Agreed) (tr : List (Entry M))
    (rto : RtoProfile) (noSend : ∀ (i : Nat) (x : Tx) (m : SendMore), tr[i]? ≠ some (Entry.sent x m)) :
    RecoveryRoundOk a tr rto := by
  apply List.all_eq_true.mpr
  intro i _
  unfold recoveryRoundBound
  cases present : tr[i]? with
  | none => rfl
  | some e =>
    cases e <;> try rfl
    exact (noSend _ _ _ present).elim

/-- `agree` sets the send shift with the scaling flag: without the peer's Window
Scale option scaling is off and the shift zero (RFC 7323 section 2.2). -/
theorem agree_shift_off {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.agreed.scaling = .Off → c'.agreed.send_shift.val = 0 := by
  cases (TcpEffect.agree_effect bR bM eR eM c mss ws stamps sack shift c').mp h with
  | agreed _ _ _ _ refresh_ok =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' refresh_ok
    intro off
    cases ws with
    | none => rfl
    | some sh =>
      unfold TcpEffect.agreePreRefresh TcpEffect.agreeScaling at off
      simp only at off
      cases off

/-- `agree` turns scaling on only with the peer's Window Scale option, and the send shift is
that option clamped to 14 (RFC 7323 sections 2.2, 2.3). -/
theorem agree_shift_on {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8)
    (h : arrive.Conn.agree bR bM eR eM c mss ws stamps sack shift = ok c') :
    c'.agreed.scaling = .On → ∃ sh : U8, ws = some sh ∧ c'.agreed.send_shift.val = min sh.val 14 := by
  cases (TcpEffect.agree_effect bR bM eR eM c mss ws stamps sack shift c').mp h with
  | agreed _ _ _ _ refresh_ok =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ c' refresh_ok
    intro on
    cases ws with
    | none =>
      unfold TcpEffect.agreePreRefresh TcpEffect.agreeScaling at on
      simp only at on
      cases on
    | some sh =>
      refine ⟨sh, rfl, ?_⟩
      unfold TcpEffect.agreePreRefresh TcpEffect.agreeSendShift
      simp only
      split
      · rename_i hgt
        have : (14 : Nat) < sh.val := hgt
        have h14 : (14#u8 : U8).val = 14 := rfl
        rw [h14]; omega
      · rename_i hle
        have : ¬ (14 : Nat) < sh.val := hle
        rw [Nat.min_eq_left (by omega)]

/-- An accepted SYN turns scaling on only with the peer's Window Scale option, and then the
send shift is that option clamped to 14 (RFC 7323 sections 2.2, 2.3). -/
theorem accept_syn_with_mtu_shift_on {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (_lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (mtu : U32) (_listen : c.state = .Listen)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack seg ends now mtu = ok c') :
    c'.agreed.scaling = .On → ∃ sh : U8, ws = some sh ∧ c'.agreed.send_shift.val = min sh.val 14 := by
  simp only [TcpEffect.accept_syn_with_mtu_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow] at run
  iterate 6 (obtain ⟨_, _, run⟩ := bind_ok_inv run)
  obtain ⟨initial, initialRun, run⟩ := bind_ok_inv run
  obtain ⟨capacity, _, run⟩ := bind_ok_inv run
  obtain ⟨shift, shiftRead, shiftBound, _⟩ := shift_for_spec capacity
  rw [shiftRead, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨irs, _, run⟩ := bind_ok_inv run
  obtain ⟨next, _, run⟩ := bind_ok_inv run
  obtain ⟨agreed, agreeRun, run⟩ := bind_ok_inv run
  have hon := agree_shift_on bR bM eR eM _ agreed mss ws seg.stamps sack shift agreeRun
  obtain ⟨ecn, _, run⟩ := bind_ok_inv run
  obtain ⟨ece, _, run⟩ := bind_ok_inv run
  obtain ⟨cwr, _, run⟩ := bind_ok_inv run
  let negotiated : conn.Agreed :=
    if (ecn && ece) && cwr then { agreed.agreed with ecn := .On } else agreed.agreed
  have hnegotiated :
      (if (ecn && ece) && cwr then ok { agreed.agreed with ecn := .On } else ok agreed.agreed) =
        ok negotiated := by
    dsimp only [negotiated]; split <;> rfl
  rw [hnegotiated, bind_ok] at run
  obtain ⟨_, _, run⟩ := bind_ok_inv run
  obtain ⟨masked, maskRun, run⟩ := bind_ok_inv run
  obtain ⟨offered, offerRun, run⟩ := bind_ok_inv run
  obtain rfl := ok_inj run
  obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result bR bM eR eM _ masked maskRun
  obtain ⟨_, rfl⟩ := TcpLayerArrive.offer_syn_window_result bR bM eR eM _ offered offerRun
  change negotiated.scaling = .On → ∃ sh : U8, ws = some sh ∧ negotiated.send_shift.val = min sh.val 14
  have hsc : negotiated.scaling = agreed.agreed.scaling := by dsimp only [negotiated]; split <;> rfl
  have hss : negotiated.send_shift = agreed.agreed.send_shift := by
    dsimp only [negotiated]; split <;> rfl
  rw [hsc, hss]
  exact hon

theorem accept_syn_shift_on {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (_lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends)
    (now : U64) (_listen : c.state = .Listen)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack seg ends now = ok c') :
    c'.agreed.scaling = .On → ∃ sh : U8, ws = some sh ∧ c'.agreed.send_shift.val = min sh.val 14 :=
  accept_syn_with_mtu_shift_on (mtu := 0#u32) bR bM eR eM _lw c c' mss ws sack seg ends now _listen run

end TcpLayerTopHandshakeListenSynTrace
