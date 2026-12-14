import TcpProtoSpec.SendStream
import TcpProtoSpec.Progress
import TcpProtoSpec.ResetProgress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Close.ReceiveState
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # A row that took the peer's FIN before sending its own has its SYN acknowledged (`TcpLayerTopRowPeerFinSynAcked`)

RFC 9293 section 3.10.7.2, LISTEN STATE: "any other control or text should be
queued for processing later"; section 3.10.7.4, seventh check: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers." The log's receive state (`receiveArrival`) moves RCV.NXT, and so
over a FIN, once the log is `established` (the peer's SYN processed and our
SYN acknowledged), or when the arrival finds FIN-WAIT-1 entered by a CLOSE in
SYN-RECEIVED (section 3.10.4: the peer's SYN processed and our FIN sent;
section 3.10.7.4: SEG.ACK = SND.UNA = ISS is a duplicate that "can be
ignored", and the text and FIN are processed).

* `activeClose_of_ourFin`: a log that sent our FIN and has consumed no FIN of
  the peer closed first (`activeClose`).
* `synAcked_or_activeClose_of_finDone`: on a valid log whose receive state has
  consumed the peer's FIN, our SYN is acknowledged (`SndState.synAcked`), or
  this side closed first with its FIN sent.
* `iss_lt_una_of_peerFin`: a row that `RowMatchesInc` its log, synchronized
  (four-tuple state other than SYN-SENT, our SYN sent) with the peer's FIN
  taken, in LAST-ACK or with no FIN of ours sent (CLOSE-WAIT), has SND.UNA past
  ISS. A CLOSING row may have SND.UNA = ISS (FIN-WAIT-1 from SYN-RECEIVED,
  then the peer's FIN).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowPeerFinSynAcked

private theorem receiveState_snoc' (a : Agreed) (pre : List Event) (e : Event) :
    receiveState a (pre ++ [e]) = receiveStep a (receiveState a pre) (pre, e) := by
  unfold receiveState
  rw [TcpProtoSpec.Progress.withPrefix_append, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- A consumed FIN stays consumed: every step keeps `finDone`. -/
private theorem finDone_snoc (a : Agreed) (pre : List Event) (e : Event) (rs : ReceiveState)
    (hrs : receiveState a pre = some rs) (hd : rs.finDone = true) :
    ∃ rs', receiveState a (pre ++ [e]) = some rs' ∧ rs'.finDone = true := by
  rw [receiveState_snoc', hrs]
  cases e with
  | received r =>
    dsimp only [receiveStep]
    unfold receiveArrival
    cases htk : r.taken
    · simp only [Bool.not_false, ↓reduceIte, Option.map_some]
      exact ⟨_, rfl, hd⟩
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hd,
        Option.map_some]
      exact ⟨_, rfl, rfl⟩
  | sent t => exact ⟨_, rfl, hd⟩
  | closed _ _ => exact ⟨rs, rfl, hd⟩
  | cwndReduced _ => exact ⟨rs, rfl, hd⟩
  | pathMtuReduced _ _ => exact ⟨rs, rfl, hd⟩
  | pathMtuConfirmed _ _ => exact ⟨rs, rfl, hd⟩
  | pathProbeRequested _ _ _ => exact ⟨rs, rfl, hd⟩
  | closeRequested _ => exact ⟨rs, rfl, hd⟩

/-- No FIN consumed after the log means none consumed at any entry's prefix. -/
private theorem peerFinSeq_none_of_mem (a : Agreed) :
    ∀ (tr : List Event), (∀ rs, receiveState a tr = some rs → rs.finDone = false) →
      ∀ pe ∈ withPrefix tr, (peerFinSeq a pe.1).isNone = true := by
  intro tr
  induction tr using List.reverseRecOn with
  | nil => intro _ pe hpe; cases hpe
  | append_singleton pre e ih =>
    intro hno pe hpe
    have hno_pre : ∀ rs, receiveState a pre = some rs → rs.finDone = false := by
      intro rs hrs
      cases hd : rs.finDone with
      | false => rfl
      | true =>
        obtain ⟨rs', h1, h2⟩ := finDone_snoc a pre e rs hrs hd
        rw [hno rs' h1] at h2
        cases h2
    rw [TcpProtoSpec.Progress.withPrefix_append, List.mem_append] at hpe
    rcases hpe with h | h
    · exact ih hno_pre pe h
    · rw [List.mem_singleton] at h
      subst h
      dsimp only
      unfold peerFinSeq
      cases hrs : receiveState a pre with
      | none => rfl
      | some rs => simp [hno_pre rs hrs]

/-- **A log that sent our FIN and consumed no FIN of the peer closed first**:
its first close request or FIN found no peer FIN taken (`activeClose`). -/
theorem activeClose_of_ourFin (a : Agreed) (tr : List Event)
    (hfin : (ourFinSeq tr).isSome = true)
    (hno : ∀ rs, receiveState a tr = some rs → rs.finDone = false) :
    activeClose a tr = true := by
  unfold activeClose
  split
  · rename_i pe hf
    exact peerFinSeq_none_of_mem a tr hno pe (List.mem_of_find?_eq_some hf)
  · rename_i hf
    exfalso
    unfold ourFinSeq at hfin
    rw [Option.isSome_map, List.find?_isSome] at hfin
    obtain ⟨t, htx, hp⟩ := hfin
    unfold txs at htx
    obtain ⟨e, he, het⟩ := List.mem_filterMap.mp htx
    cases e with
    | sent t' =>
      cases het
      obtain ⟨q, hq⟩ := TcpProtoSpec.ResetProgress.withPrefixAux_mem [] tr (.sent t) he
      have hnone := List.find?_eq_none.mp hf (q, .sent t) hq
      exact hnone hp
    | _ => cases het

#print axioms activeClose_of_ourFin

private theorem activeClose_snoc_of_true (a : Agreed) (pre : List Event) (e : Event)
    (h : activeClose a pre = true) : activeClose a (pre ++ [e]) = true := by
  unfold activeClose at h ⊢
  rw [TcpProtoSpec.Progress.withPrefix_append, List.find?_append]
  split at h
  · rename_i pe hf
    rw [hf]
    simpa using h
  · cases h

private theorem ourFinSeq_isSome_snoc (pre : List Event) (e : Event)
    (h : (ourFinSeq pre).isSome = true) : (ourFinSeq (pre ++ [e])).isSome = true := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hp : (List.filterMap Event.tx? pre).find?
      (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | none => simp [hp] at h
  | some _ => simp

/-- **A consumed FIN means our SYN is acknowledged, or this side closed
first with its FIN sent**: on a log every entry of which is correct after the
ones before it (`EventOk`, as `ValidTraceUntimed` has), a receive state with
the peer's FIN consumed comes with `(sndState a p).synAcked`, or with
`activeClose a p` and our FIN sent (the arrival that took the FIN found
FIN-WAIT-1 entered by a CLOSE in SYN-RECEIVED, RFC 9293 sections 3.10.4 and
3.10.7.4). -/
theorem synAcked_or_activeClose_of_finDone {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe) :
    ∀ rs, receiveState a p = some rs → rs.finDone = true →
      (sndState a p).synAcked = true ∨
        (activeClose a p = true ∧ (ourFinSeq p).isSome = true) := by
  induction p using List.reverseRecOn with
  | nil =>
    intro rs hrs _
    have h0 : receiveState a [] = none := rfl
    rw [h0] at hrs
    cases hrs
  | append_singleton pre e ih =>
    intro rs hrs hdone
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net (cfgOf secret) a pe := fun pe hpe =>
      hEvs pe (by rw [TcpProtoSpec.Progress.withPrefix_append]; exact List.mem_append_left _ hpe)
    have hev_last : EventOk net (cfgOf secret) a (pre, e) :=
      hEvs (pre, e) (by
        rw [TcpProtoSpec.Progress.withPrefix_append]
        exact List.mem_append_right _ (List.mem_singleton_self _))
    by_cases hbefore : ∃ rs0, receiveState a pre = some rs0 ∧ rs0.finDone = true
    · obtain ⟨rs0, h0, hd0⟩ := hbefore
      rcases ih hpre_evs rs0 h0 hd0 with h | ⟨hac, hof⟩
      · exact Or.inl (TcpProtoSpec.SendStream.sndState_synAcked_append a pre [e] h)
      · exact Or.inr ⟨activeClose_snoc_of_true a pre e hac, ourFinSeq_isSome_snoc pre e hof⟩
    · have hold : ∀ rs0, receiveState a pre = some rs0 → rs0.finDone = false := by
        intro rs0 h0
        cases hd : rs0.finDone with
        | false => rfl
        | true => exact absurd ⟨rs0, h0, hd⟩ hbefore
      rw [receiveState_snoc'] at hrs
      have hkeep : receiveState a pre = some rs → False := by
        intro h0
        rw [hold rs h0] at hdone
        cases hdone
      cases e with
      | received r =>
        dsimp only [receiveStep] at hrs
        cases harr : receiveArrival a pre (receiveState a pre) r with
        | none =>
          rw [harr] at hrs
          cases hrs
        | some q =>
          rw [harr] at hrs
          injection hrs with hq
          subst hq
          have hq_done : q.finDone = true := hdone
          cases hready : (established a (pre ++ [.received r]) ||
              ((peerSyn pre).isSome && (ourFinSeq pre).isSome)) with
          | false =>
            rw [TcpLayerTopCloseArriveTwSpec.receiveArrival_finDone_false hpre_evs hev_last
              hready hold q harr] at hq_done
            cases hq_done
          | true =>
            rcases Bool.or_eq_true_iff.mp hready with hest | hfw
            · left
              unfold established at hest
              exact (Bool.and_eq_true _ _ |>.mp hest).2
            · right
              have hof : (ourFinSeq pre).isSome = true := (Bool.and_eq_true _ _ |>.mp hfw).2
              exact ⟨activeClose_snoc_of_true a pre _ (activeClose_of_ourFin a pre hof hold),
                ourFinSeq_isSome_snoc pre _ hof⟩
      | sent t =>
        dsimp only [receiveStep] at hrs
        cases h0 : receiveState a pre with
        | none =>
          rw [h0] at hrs
          cases hrs
        | some rs0 =>
          rw [h0] at hrs
          injection hrs with hq
          subst hq
          have h1 : rs0.finDone = true := hdone
          rw [hold rs0 h0] at h1
          cases h1
      | closed _ _ => exact (hkeep hrs).elim
      | cwndReduced _ => exact (hkeep hrs).elim
      | pathMtuReduced _ _ => exact (hkeep hrs).elim
      | pathMtuConfirmed _ _ => exact (hkeep hrs).elim
      | pathProbeRequested _ _ _ => exact (hkeep hrs).elim
      | closeRequested _ => exact (hkeep hrs).elim

#print axioms synAcked_or_activeClose_of_finDone


section Row

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **A synchronized row that took the peer's FIN before sending its own has
SND.UNA past ISS**: the row's receive state has the FIN consumed
(`rcv_sync`), so the log's latch of our SYN's acknowledgment is set or this
side closed first with its FIN sent (`synAcked_or_activeClose_of_finDone`).
A LAST-ACK row's log did not close first (`state_sync`: `lastAck` reads
`!activeClose`), and a row with no FIN of ours sent has none in its log
(`fin_sent_iff`); so the latch is set, and `snd_sync` reads it as
ISS < SND.UNA. A CLOSING row is not covered: FIN-WAIT-1 entered by a CLOSE
in SYN-RECEIVED takes the peer's FIN with SND.UNA = ISS (RFC 9293 section
3.10.7.4). -/
theorem iss_lt_una_of_peerFin {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c : conn.Conn B E} {inc : Inc Msg}
    (hEvs : ∀ pe ∈ withPrefix inc.proto, EventOk net (cfgOf secret) inc.agreed pe)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hnss : c.state ≠ .SynSent) (hiss_max : c.send.iss.val < c.send.max.val)
    (hrfin : c.recv.fin = true)
    (hrow : c.state = .LastAck ∨ c.send.fin = conn.Fin.None ∨ c.send.fin = conn.Fin.Queued) :
    c.send.iss.val < c.send.una.val := by
  obtain ⟨rs, hrs, -, hfd, -⟩ := hm.rcv_sync hft hnss
  obtain ⟨-, -, -, hsa, -⟩ := hm.snd_sync hft hiss_max
  rcases synAcked_or_activeClose_of_finDone hEvs rs hrs (hfd.trans hrfin) with h1 | ⟨hac, hof⟩
  · rw [hsa] at h1
    exact of_decide_eq_true h1
  · exfalso
    rcases hrow with hla | hnf
    · obtain ⟨-, -, hlast, -⟩ := hm.state_sync hft
      rw [hla] at hlast
      unfold lastAck at hlast
      rw [hac] at hlast
      simp at hlast
    · have hnone := (hm.fin_sent_iff hft).2 hnf
      rw [hnone] at hof
      cases hof

#print axioms iss_lt_una_of_peerFin

/-- **No peer FIN on a SYN-RECEIVED log** (RFC 9293 section 3.10.7.4: before
ESTABLISHED every FIN-bearing segment without <SYN> is dropped or answered,
and the receive state moves RCV.NXT over a FIN only once the log is
established or our FIN is sent): a log in the SYN-RECEIVED phase has the
peer's SYN, our SYN unacknowledged and no FIN of ours, so by
`synAcked_or_activeClose_of_finDone` its receive state has consumed no FIN. -/
theorem peerFinSeq_none_of_synReceived {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {a : Agreed} {p : List Event}
    (hEvs : ∀ pe ∈ withPrefix p, EventOk net (cfgOf secret) a pe)
    (hph : phase a p = .synReceived) : peerFinSeq a p = none := by
  have hps : (peerSyn p).isSome = true := by
    unfold phase at hph
    cases h : (peerSyn p).isSome
    · have he : established a p = false := by unfold established; rw [h]; rfl
      rw [he, h] at hph
      simp only [Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hph
      split at hph <;> cases hph
    · rfl
  have hfin : (ourFinSeq p).isSome = false := by
    cases hf : (ourFinSeq p).isSome
    · rfl
    · unfold phase at hph
      rw [hps, hf] at hph
      simp at hph
  have hsa : (sndState a p).synAcked = false := by
    cases hs : (sndState a p).synAcked
    · rfl
    · have he : established a p = true := by unfold established; rw [hps, hs]; rfl
      unfold phase at hph
      rw [he] at hph
      simp at hph
  unfold peerFinSeq
  cases hrs : receiveState a p with
  | none => rfl
  | some rs =>
    cases hd : rs.finDone with
    | false => simp [hd]
    | true =>
      exfalso
      rcases synAcked_or_activeClose_of_finDone hEvs rs hrs hd with h | ⟨_, hof⟩
      · rw [hsa] at h; cases h
      · rw [hfin] at hof; cases hof

#print axioms peerFinSeq_none_of_synReceived

/-- A SYN-RECEIVED row has taken no FIN of the peer (`rcv_sync` on
`peerFinSeq_none_of_synReceived`). -/
theorem synRecv_recv_fin_false {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat}
    {c : conn.Conn B E} {inc : Inc Msg}
    (hEvs : ∀ pe ∈ withPrefix inc.proto, EventOk net (cfgOf secret) inc.agreed pe)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc) (hst : c.state = .SynReceived)
    (hph : phase inc.agreed inc.proto = .synReceived) : c.recv.fin = false := by
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨rs, -, -, -, -, hpf, -⟩ := hm.rcv_sync hft hnss
  rw [peerFinSeq_none_of_synReceived hEvs hph] at hpf
  exact hpf.symm

#print axioms synRecv_recv_fin_false


end Row

end TcpLayerTopRowPeerFinSynAcked
