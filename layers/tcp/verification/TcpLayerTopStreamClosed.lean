import TcpLayerTopFrame
import TcpLayerTopDataRfc
import TcpLayerTopHandshakeEstRxTrace
import TcpLayerTopTimersRtoRfc

/-! # TcpLayerTopStreamClosed: `RowMatchesInc.stream_closed` across appended entries, and at a send

`StreamClosed` says every trigger of a mandatory congestion or CWR response in the connection
log is followed by its record. Appending entries that hold no trigger keeps it:

* `QuietEntry`: an entry that is no trigger: not a processed arrival, not a congestion record,
  not a path-MTU reduction. A non-processed arrival leaves SND.UNA, so it acknowledges nothing
  new (`sndState_snoc_rx_nonProcess`).
* `StreamClosed.append`: the closing records of the old triggers stay in the longer log.

At a send, each record lies before the send (`StreamClosed.congRec_new_ack` and the other four
field producers): they are the `EmitStreamOblResidual` fields of the same names, read off the
log the send is appended to.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
set_option autoImplicit false

namespace TcpLayerTopStreamClosed

/-- An entry that triggers no response `StreamClosed` reads. A retransmission-timer expiry is
a trigger (`tim`, `cwndTim`). -/
def QuietEntry : Entry Msg → Prop
  | .received r _ => r.d.action ≠ .process
  | .congestion _ _ => False
  | .wire (.pathMtuReduced _ _) => False
  | .wire (.received _) => False
  | .timerExpired _ => False
  | _ => True

/-- A data user call (SEND, RECEIVE, accepted or refused) is no trigger. -/
theorem quiet_of_dataUser {e : Entry Msg} (h : TcpLayerTopDataRfc.IsDataUserEntry e) : QuietEntry e := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial

/-- A non-processed arrival leaves `SND` as it was. -/
theorem sndState_snoc_nonProcess (a : Agreed) (p : List Event) (x : Rx)
    (hne : x.d.action ≠ .process) :
    sndState a (p ++ [.received x]) = sndState a p := by
  unfold sndState
  rw [Uniq.withPrefix_snoc, List.foldl_append]
  have hb : (x.d.action == .process) = false := by
    cases h : x.d.action <;> simp_all
  simp [sndStep, hb]

/-! ## TIME-WAIT, once reached, stays

`twLive` (TIME-WAIT with the ISS chosen) holds on after every event but a processed arrival:
a send moves SND.NXT only, a non-processed arrival leaves `SND` alone, the peer's FIN once
taken stays taken (`receiveArrival` keeps a finished state), and the first CLOSE or FIN sent
stays the first. -/

theorem sndState_snoc (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState; rw [Uniq.withPrefix_snoc, List.foldl_append]; rfl

theorem receiveState_snoc (a : Agreed) (p : List Event) (e : Event) :
    receiveState a (p ++ [e]) = receiveStep a (receiveState a p) (p, e) := by
  unfold receiveState; rw [Uniq.withPrefix_snoc, List.foldl_append]; rfl

theorem peerFinSeq_snoc_of_some (a : Agreed) (p : List Event) (e : Event) {fs : UInt32}
    (h : peerFinSeq a p = some fs) : peerFinSeq a (p ++ [e]) = some fs := by
  unfold peerFinSeq at h ⊢
  rw [receiveState_snoc]
  cases hq : receiveState a p with
  | none => rw [hq] at h; cases h
  | some q =>
    rw [hq] at h
    have hfd : q.finDone = true := by
      cases hd : q.finDone
      · simp [hd] at h
      · rfl
    cases e with
    | received r =>
      unfold receiveStep receiveArrival
      cases ht : r.taken <;> simpa [ht, hfd] using h
    | _ => simpa [receiveStep] using h

theorem activeClose_snoc_of_true (a : Agreed) (p : List Event) (e : Event)
    (h : activeClose a p = true) : activeClose a (p ++ [e]) = true := by
  unfold activeClose at h ⊢
  rw [Uniq.withPrefix_snoc, List.find?_append]
  split at h
  · rename_i pe hpe
    rw [hpe]
    simpa using h
  · cases h

theorem ourFinSeq_snoc_of_some (p : List Event) (e : Event) {fs : UInt32}
    (h : ourFinSeq p = some fs) : ourFinSeq (p ++ [e]) = some fs := by
  unfold ourFinSeq txs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  rw [ht]
  rfl

/-- **TIME-WAIT, once reached with the ISS chosen, holds after any event but a processed
arrival.** -/
theorem twLive_snoc (a : Agreed) (p : List Event) (e : Event)
    (hne : ∀ r, e = .received r → r.d.action ≠ .process) (h : twLive a p = true) :
    twLive a (p ++ [e]) = true := by
  unfold twLive timeWait at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hac, hofa⟩, hpf⟩, hiss⟩ := h
  have hsnd : (sndState a (p ++ [e])).una = (sndState a p).una ∧
      (sndState a (p ++ [e])).iss = (sndState a p).iss := by
    rw [sndState_snoc]
    cases e with
    | sent t =>
      unfold sndStep
      simp only
      split
      · exact ⟨rfl, rfl⟩
      · cases hi : (sndState a p).iss with
        | none => rw [hi] at hiss; cases hiss
        | some _ => exact ⟨rfl, rfl⟩
    | received r =>
      have hb : (r.d.action == .process) = false := by
        have := hne r rfl
        cases hr : r.d.action <;> simp_all
      unfold sndStep
      simp [hb]
    | _ => exact ⟨rfl, rfl⟩
  have hfs : ∃ fs, ourFinSeq p = some fs := by
    unfold ourFinAcked at hofa
    cases hf : ourFinSeq p with
    | none => rw [hf] at hofa; cases hofa
    | some fs => exact ⟨fs, rfl⟩
  obtain ⟨fs, hfs⟩ := hfs
  obtain ⟨pf, hpf'⟩ : ∃ pf, peerFinSeq a p = some pf := by
    cases hq : peerFinSeq a p with
    | none => rw [hq] at hpf; cases hpf
    | some pf => exact ⟨pf, rfl⟩
  refine ⟨⟨⟨activeClose_snoc_of_true a p e hac, ?_⟩, ?_⟩, ?_⟩
  · unfold ourFinAcked at hofa ⊢
    rw [ourFinSeq_snoc_of_some p e hfs, hsnd.1]
    rw [hfs] at hofa
    exact hofa
  · rw [peerFinSeq_snoc_of_some a p e hpf']; rfl
  · rw [hsnd.2]; exact hiss

/-- `twLive_snoc` over appended entries none of which is a processed arrival. -/
theorem twLive_append (a : Agreed) (tr es : List (Entry Msg))
    (hes : ∀ e ∈ es, ∀ r, e.event? = some (.received r) → r.d.action ≠ .process)
    (h : twLive a (proj tr) = true) : twLive a (proj (tr ++ es)) = true := by
  induction es using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton es e ih =>
    have ih' := ih (fun e' he' => hes e' (List.mem_append_left _ he'))
    have hp : proj (tr ++ (es ++ [e])) = proj (tr ++ es) ++ (e.event?).toList := by
      unfold proj; rw [← List.append_assoc, List.filterMap_append]
      cases h : e.event? <;> simp [h]
    rw [hp]
    cases hev : e.event? with
    | none => simpa using ih'
    | some ev =>
      simp only [Option.toList]
      exact twLive_snoc a _ ev (fun r hr => hes e (by simp) r (by rw [hev, hr])) ih'

/-- A quiet entry is no processed arrival. -/
theorem quiet_noProcess {e : Entry Msg} (hq : QuietEntry e) :
    ∀ r, e.event? = some (.received r) → r.d.action ≠ .process := by
  intro r hr
  cases e with
  | received r' m => simp only [Entry.event?, Option.some.injEq, Event.received.injEq] at hr; subst hr; exact hq
  | wire w => cases w <;> simp_all [Entry.event?, QuietEntry]
  | sent x m => simp [Entry.event?] at hr
  | user t u => cases u <;> simp [Entry.event?] at hr
  | _ => simp [Entry.event?] at hr

private theorem split_getElem {tr sfx : List (Entry Msg)} {i : Nat} {e : Entry Msg}
    (h : (tr ++ sfx)[i]? = some e) :
    (i < tr.length ∧ tr[i]? = some e) ∨
      (tr.length ≤ i ∧ sfx[i - tr.length]? = some e) := by
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at h
    exact Or.inl ⟨hi, h⟩
  · right
    rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h
    exact ⟨Nat.le_of_not_lt hi, h⟩

private theorem old_record {tr sfx : List (Entry Msg)} {k : Nat} {e : Entry Msg}
    (hk : k < tr.length) (h : tr[k]? = some e) :
    k < (tr ++ sfx).length ∧ (tr ++ sfx)[k]? = some e := by
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_left hk]
  exact h

/-- An appended congestion record that closes its own `cwndCong` trigger: when it cuts cwnd
(not the deflation that ends recovery) after ECT was sent, a `.cwndReduced` record follows it
in the same suffix. -/
def CongClosed (a : Agreed) (tr sfx : List (Entry Msg)) (j : Nat) (e : Entry Msg) : Prop :=
  ∃ t c, e = .congestion t c ∧
    ∀ pc, congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc →
      (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) →
      isRecoveryDeflation a ((tr ++ sfx).take (tr.length + j)) = false →
      ectEver (proj ((tr ++ sfx).take (tr.length + j))) = true →
      ∃ k t', j < k ∧ sfx[k]? = some (.wire (.cwndReduced t'))

/-- An appended arrival that closes its own triggers within the suffix (its reaction): each
closure an arrival can trigger (`ack`, `ecn`, `cwndEce`) finds its record later in `sfx`. -/
def RxClosed (a : Agreed) (tr sfx : List (Entry Msg)) (j : Nat) (e : Entry Msg) : Prop :=
  ∃ r m', e = .received r m' ∧
    (acksNew a (proj ((tr ++ sfx).take (tr.length + j))) r = true →
      inRecovery a ((tr ++ sfx).take (tr.length + j)) = true →
      (lossEpisode a ((tr ++ sfx).take (tr.length + j))).1.isNone = true →
      ∀ pc, congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc →
      ∃ k t c, j < k ∧ sfx[k]? = some (.congestion t c) ∧ c.cwnd ≤ pc.ssthresh) ∧
    (∀ pc, r.d.action = .process → r.seg.header.flags.ece = true →
      established a (proj ((tr ++ sfx).take (tr.length + j))) = true →
      twLive a (proj (tr ++ sfx)) = false →
      ecnMayMark (proj ((tr ++ sfx).take (tr.length + j))) = true →
      congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc →
      reducedThisWindow a ((tr ++ sfx).take (tr.length + j)) = false →
      ∃ k t c, j < k ∧ sfx[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn ((tr ++ sfx).take (tr.length + j))
          then max (7 * flightSize a (proj ((tr ++ sfx).take (tr.length + j))) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn ((tr ++ sfx).take (tr.length + j)))
          (flightSize a (proj ((tr ++ sfx).take (tr.length + j)))) c.smss) ∧
    (∀ pc, r.d.action = .process → r.seg.header.flags.ece = true →
      established a (proj ((tr ++ sfx).take (tr.length + j))) = true →
      twLive a (proj (tr ++ sfx)) = false →
      ecnMayMark (proj ((tr ++ sfx).take (tr.length + j))) = true →
      ectEver (proj ((tr ++ sfx).take (tr.length + j))) = true →
      congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a ((tr ++ sfx).take (tr.length + j)) = false →
      ∃ k t', j < k ∧ sfx[k]? = some (.wire (.cwndReduced t')))

/-- An appended path-MTU reduction that closes its own `pmtu` trigger: when it leaves the sender
unable to send a segment of the recorded SMSS, a congestion record follows it in the suffix. -/
def PmtuClosed (net? : Option Network) (a : Agreed) (tr sfx : List (Entry Msg)) (j : Nat)
    (e : Entry Msg) : Prop :=
  ∃ t n, e = .wire (.pathMtuReduced t n) ∧
    ∀ pc, congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc →
    ∀ net rb key, net? = some net →
    smssCap (tcpLocalConfigOf rb key) net a ((tr ++ sfx).take (tr.length + j + 1)) < pc.smss →
    ∃ k t' c, j < k ∧ sfx[k]? = some (.congestion t' c)

/-- An appended retransmission-timer expiry that closes its own `tim` and `cwndTim` triggers:
in ESTABLISHED, something outstanding and not the lone zero-window probe, a congestion record
with cwnd at most SMSS (and ssthresh at most the loss threshold on a first timeout) follows it
in the suffix, and so does `.cwndReduced` once ECT was sent. -/
def TimClosed (a : Agreed) (tr sfx : List (Entry Msg)) (j : Nat) (e : Entry Msg) : Prop :=
  ∃ t, e = .timerExpired t ∧
    (established a (proj ((tr ++ sfx).take (tr.length + j))) = true →
      (congestionNow ((tr ++ sfx).take (tr.length + j))).isSome = true →
      earliestOutstanding a (proj ((tr ++ sfx).take (tr.length + j))) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj ((tr ++ sfx).take (tr.length + j))) = false →
      ∃ k t' c, j < k ∧ sfx[k]? = some (.congestion t' c) ∧ c.cwnd ≤ c.smss ∧
        (resentByTimer a ((tr ++ sfx).take (tr.length + j)) = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn ((tr ++ sfx).take (tr.length + j)))
            (flightSize a (proj ((tr ++ sfx).take (tr.length + j)))) c.smss)) ∧
    (established a (proj ((tr ++ sfx).take (tr.length + j))) = true →
      ectEver (proj ((tr ++ sfx).take (tr.length + j))) = true →
      earliestOutstanding a (proj ((tr ++ sfx).take (tr.length + j))) ≠ none →
      onlyZeroWindowProbeOutstanding a (proj ((tr ++ sfx).take (tr.length + j))) = false →
      ∃ k t', j < k ∧ sfx[k]? = some (.wire (.cwndReduced t')))

/-- An appended entry that is no open trigger: logged while no congestion state is in force
(every closure's trigger but an expiry's `cwndTim` needs one) and no expiry, quiet, a
congestion record its suffix closes, an arrival its suffix closes, a path-MTU reduction its
suffix closes, or an expiry its suffix closes. -/
def AppendOk (net? : Option Network) (a : Agreed) (tr sfx : List (Entry Msg)) : Prop :=
  ∀ j e, sfx[j]? = some e →
    (congestionNow ((tr ++ sfx).take (tr.length + j)) = none ∧ ∀ t, e ≠ .timerExpired t) ∨
      QuietEntry e ∨ CongClosed a tr sfx j e ∨ RxClosed a tr sfx j e ∨
      PmtuClosed net? a tr sfx j e ∨ TimClosed a tr sfx j e

/-- An arrival that acknowledges nothing new, with the log after the step in TIME-WAIT,
closes every closure it could open. -/
theorem rxClosed_of_timeWait {a : Agreed} {tr sfx : List (Entry Msg)} {j : Nat} {r : Rx}
    {m' : RecvMore}
    (hack : acksNew a (proj ((tr ++ sfx).take (tr.length + j))) r = false)
    (htw : twLive a (proj (tr ++ sfx)) = true) :
    RxClosed a tr sfx j (.received r m') :=
  ⟨r, m', rfl, fun h => (by rw [hack] at h; cases h),
    fun _ _ _ _ h => (by rw [htw] at h; cases h),
    fun _ _ _ _ h => (by rw [htw] at h; cases h)⟩

private theorem lift_sfx {tr sfx : List (Entry Msg)} {k : Nat} {e : Entry Msg}
    (hk : sfx[k]? = some e) :
    tr.length + k < (tr ++ sfx).length ∧ (tr ++ sfx)[tr.length + k]? = some e := by
  refine ⟨?_, ?_⟩
  · have := (List.getElem?_eq_some_iff.1 hk).1
    rw [List.length_append]; omega
  · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]; exact hk

/-- A congestion record that does not cut cwnd closes its `cwndCong` trigger. -/
theorem congClosed_of_noCut {a : Agreed} {tr sfx : List (Entry Msg)} {j t : Nat}
    {c pc0 : CongestionVars}
    (hpc : congestionNow ((tr ++ sfx).take (tr.length + j)) = some pc0) (hle : pc0.cwnd ≤ c.cwnd) :
    CongClosed a tr sfx j (.congestion t c) :=
  ⟨t, c, rfl, fun pc hpc' hlt => by rw [hpc] at hpc'; cases hpc'; omega⟩

/-- **Entries that hold no open trigger keep `StreamClosed`.** -/
theorem _root_.TcpLayerTopInv.StreamClosed.append_ok {net? : Option Network} {a : Agreed}
    {tr sfx : List (Entry Msg)}
    (h : StreamClosed net? a tr) (ok : AppendOk net? a tr sfx)
    (htw : twLive a (proj tr) = true → twLive a (proj (tr ++ sfx)) = true) :
    StreamClosed net? a (tr ++ sfx) := by
  have htw' : twLive a (proj (tr ++ sfx)) = false → twLive a (proj tr) = false := by
    intro hn; cases ho : twLive a (proj tr)
    · rfl
    · rw [htw ho] at hn; cases hn
  have alt : ∀ i e, tr.length ≤ i → sfx[i - tr.length]? = some e →
      ∀ pc, congestionNow ((tr ++ sfx).take i) = some pc →
        QuietEntry e ∨ CongClosed a tr sfx (i - tr.length) e ∨
          RxClosed a tr sfx (i - tr.length) e ∨ PmtuClosed net? a tr sfx (i - tr.length) e ∨
          TimClosed a tr sfx (i - tr.length) e := by
    intro i e hle hj pc hpc
    rcases ok (i - tr.length) e hj with ⟨hn, _⟩ | hq
    · rw [Nat.add_sub_cancel' hle, hpc] at hn; cases hn
    · exact hq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i r m' hi hacks hrec hlep pc hpc
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hacks hrec hlep hpc
      obtain ⟨k, t, c, hik, hkl, hk, hle⟩ := h.ack i r m' hi' hacks hrec hlep pc hpc
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t, c, hik, hkl', hk', hle⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases alt i _ hle hj pc hpc with hq | ⟨_, _, he, _⟩ | ⟨r', m'', he, hcl, _, _⟩ | ⟨_, _, he, _⟩ |
        ⟨_, he, _⟩
      · have hq : r.d.action ≠ .process := hq
        exfalso
        unfold acksNew at hacks
        rw [sndState_snoc_nonProcess _ _ _ hq, TcpLayerArrive.lt32_nat] at hacks
        simp at hacks
      · cases he
      · cases he
        obtain ⟨k, t, c, hjk, hk, hle'⟩ := hcl (by rw [hi2]; exact hacks) (by rw [hi2]; exact hrec)
          (by rw [hi2]; exact hlep) pc (by rw [hi2]; exact hpc)
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t, c, by omega, hkl, hk', hle'⟩
      · cases he
      · cases he
  · intro i t n hi pc hpc net rb key hnet hcap
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc
      rw [List.take_append_of_le_length (by omega : i + 1 ≤ tr.length)] at hcap
      obtain ⟨k, t', c, hik, hkl, hk⟩ := h.pmtu i t n hi' pc hpc net rb key hnet hcap
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', c, hik, hkl', hk'⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases alt i _ hle hj pc hpc with hq | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨t0, n0, he, hcl⟩ |
        ⟨_, he, _⟩
      · exact (show False from hq).elim
      · cases he
      · cases he
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t', c, hjk, hk⟩ := hcl pc hpc net rb key hnet hcap
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t', c, by omega, hkl, hk'⟩
      · cases he
  · intro i r m' pc hi hact hece hest htw0 hmay hpc hred
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hpc hred ⊢
      obtain ⟨k, t, c, hik, hkl, hk, h1, h2⟩ := h.ecn i r m' pc hi' hact hece hest (htw' htw0) hmay hpc hred
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t, c, hik, hkl', hk', h1, h2⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases alt i _ hle hj pc hpc with hq | ⟨_, _, he, _⟩ | ⟨r', m'', he, _, hcl, _⟩ | ⟨_, _, he, _⟩ |
        ⟨_, he, _⟩
      · exact absurd hact hq
      · cases he
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t, c, hjk, hk, h1, h2⟩ := hcl pc hact hece hest htw0 hmay hpc hred
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t, c, by omega, hkl, hk', h1, h2⟩
      · cases he
      · cases he
  · intro i t c pc hi hpc hlt' hdef hect
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hpc hdef hect
      obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndCong i t c pc hi' hpc hlt' hdef hect
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', hik, hkl', hk'⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases alt i _ hle hj pc hpc with hq | ⟨t0, c0, he, hcl⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ |
        ⟨_, he, _⟩
      · exact (show False from hq).elim
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t', hjk, hk⟩ := hcl pc hpc hlt' hdef hect
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t', by omega, hkl, hk'⟩
      · cases he
      · cases he
      · cases he
  · intro i r m' pc hi hact hece hest htw0 hmay hect hpc hcw hred
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hmay hect hpc hred
      obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndEce i r m' pc hi' hact hece hest (htw' htw0) hmay hect hpc hcw hred
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', hik, hkl', hk'⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases alt i _ hle hj pc hpc with hq | ⟨_, _, he, _⟩ | ⟨r', m'', he, _, _, hcl⟩ | ⟨_, _, he, _⟩ |
        ⟨_, he, _⟩
      · exact absurd hact hq
      · cases he
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t', hjk, hk⟩ := hcl pc hact hece hest htw0 hmay hect hpc hcw hred
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t', by omega, hkl, hk'⟩
      · cases he
      · cases he
  · intro i t hi hest hcs heo hzwp
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hcs heo hzwp ⊢
      obtain ⟨k, t', c, hik, hkl, hk, h1, h2⟩ := h.tim i t hi' hest hcs heo hzwp
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', c, hik, hkl', hk', h1, h2⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hcs
      rcases alt i _ hle hj pc hpc with hq | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ |
        ⟨_, he, hcl, _⟩
      · exact (show False from hq).elim
      · cases he
      · cases he
      · cases he
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t', c, hjk, hk, h1, h2⟩ := hcl hest hcs heo hzwp
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t', c, by omega, hkl, hk', h1, h2⟩
  · intro i t hi hest hect heo hzwp
    rcases split_getElem hi with ⟨hlt, hi'⟩ | ⟨hle, hj⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hest hect heo hzwp
      obtain ⟨k, t', hik, hkl, hk⟩ := h.cwndTim i t hi' hest hect heo hzwp
      obtain ⟨hkl', hk'⟩ := old_record (sfx := sfx) hkl hk
      exact ⟨k, t', hik, hkl', hk'⟩
    · have hi2 : tr.length + (i - tr.length) = i := Nat.add_sub_cancel' hle
      rcases ok (i - tr.length) _ hj with ⟨_, hnt⟩ | hq | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩ |
        ⟨_, _, he, _⟩ | ⟨_, he, _, hcl⟩
      · exact absurd rfl (hnt t)
      · exact (show False from hq).elim
      · cases he
      · cases he
      · cases he
      · cases he
        rw [hi2] at hcl
        obtain ⟨k, t', hjk, hk⟩ := hcl hest hect heo hzwp
        obtain ⟨hkl, hk'⟩ := lift_sfx (tr := tr) hk
        exact ⟨tr.length + k, t', by omega, hkl, hk'⟩

theorem appendOk_of_quiet {net? : Option Network} {a : Agreed} {tr sfx : List (Entry Msg)}
    (quiet : ∀ e ∈ sfx, QuietEntry e) : AppendOk net? a tr sfx :=
  fun _ e hj => Or.inr (Or.inl (quiet e (List.mem_of_getElem? hj)))

/-- **Quiet entries keep `StreamClosed`.** -/
theorem _root_.TcpLayerTopInv.StreamClosed.append {net? : Option Network} {a : Agreed}
    {tr sfx : List (Entry Msg)}
    (h : StreamClosed net? a tr) (quiet : ∀ e ∈ sfx, QuietEntry e) :
    StreamClosed net? a (tr ++ sfx) :=
  h.append_ok (appendOk_of_quiet quiet)
    (twLive_append a tr sfx (fun e he => quiet_noProcess (quiet e he)))

/-- `StreamClosed.append` with the network and the log given by equations. -/
theorem _root_.TcpLayerTopInv.StreamClosed.append_eq {n n' : Option Network} {a : Agreed}
    {tr tr' sfx : List (Entry Msg)}
    (h : StreamClosed n a tr) (hn : n' = n) (htr : tr' = tr ++ sfx)
    (quiet : ∀ e ∈ sfx, QuietEntry e) : StreamClosed n' a tr' := by
  subst hn htr; exact h.append quiet

private theorem peerSyn_isSome_append' (p q : List Event)
    (h : (peerSyn p).isSome = true) : (peerSyn (p ++ q)).isSome = true := by
  unfold peerSyn rxs at h ⊢
  rw [List.filterMap_append, List.find?_append]
  cases hp : (List.filterMap Event.rx? p).find? (fun r => r.seg.isSyn && r.d.action == .process) with
  | none => simp [hp] at h
  | some _ => simp

/-- ESTABLISHED (peer SYN taken, our SYN acknowledged) holds on after any longer log. -/
theorem established_append (a : Agreed) (p q : List Event)
    (h : established a p = true) : established a (p ++ q) = true := by
  unfold established at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨peerSyn_isSome_append' p q h.1, TcpProtoSpec.SendStream.sndState_synAcked_append a p q h.2⟩

/-- The send sequence variables (ISS, SND.NXT, SND.UNA, our SYN acknowledged, SND.WL1 and
SND.WL2) do not read the Agreed parameters: only the window widths read the window scale. -/
theorem sndState_seq_agreed (a b : Agreed) (p : List Event) :
    (sndState a p).iss = (sndState b p).iss ∧ (sndState a p).nxt = (sndState b p).nxt ∧
      (sndState a p).una = (sndState b p).una ∧
      (sndState a p).synAcked = (sndState b p).synAcked ∧
      (sndState a p).wnd.map (fun w => (w.1, w.2.1)) =
        (sndState b p).wnd.map (fun w => (w.1, w.2.1)) := by
  induction p using List.reverseRecOn with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | append_singleton p e ih =>
    rw [sndState_snoc a, sndState_snoc b]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    generalize sndState a p = x at *
    generalize sndState b p = y at *
    cases e with
    | sent t =>
      have hk : keepAliveForm x t.seg = keepAliveForm y t.seg := by
        unfold keepAliveForm; rw [h2, h3, h4]
      unfold sndStep
      simp only [hk, h1]
      split
      · exact ⟨h1, h2, h3, h4, h5⟩
      · cases y.iss with
        | none =>
          split
          · exact ⟨rfl, rfl, rfl, h4, h5⟩
          · exact ⟨h1, h2, h3, h4, h5⟩
        | some _ => simp only [h2]; exact ⟨h1, rfl, h3, h4, h5⟩
    | received r =>
      unfold sndStep
      simp only [h1, h2, h3, h4]
      have hwn : x.wnd.isNone = y.wnd.isNone := by
        cases hx : x.wnd <;> cases hy : y.wnd <;> rw [hx, hy] at h5 <;> simp_all
      have hnew : ∀ (pe : Option Rx) (ak : UInt32),
          (match x.wnd with
            | none => initialNewer pe y.iss r.seg.header.seq ak
            | some (wl1, wl2, _) => lt32 wl1 r.seg.header.seq || (wl1 == r.seg.header.seq && le32 wl2 ak)) =
          (match y.wnd with
            | none => initialNewer pe y.iss r.seg.header.seq ak
            | some (wl1, wl2, _) => lt32 wl1 r.seg.header.seq || (wl1 == r.seg.header.seq && le32 wl2 ak)) := by
        intro pe ak
        cases hx : x.wnd with
        | none => cases hy : y.wnd with
          | none => rfl
          | some w => rw [hx, hy] at h5; cases h5
        | some wx => cases hy : y.wnd with
          | none => rw [hx, hy] at h5; cases h5
          | some wy =>
            rw [hx, hy] at h5
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h5
            obtain ⟨wx1, wx2, wx3⟩ := wx
            obtain ⟨wy1, wy2, wy3⟩ := wy
            simp only at h5 ⊢
            rw [h5.1, h5.2]
      rw [hwn]
      split
      · simp only [hnew]
        refine ⟨rfl, rfl, rfl, rfl, ?_⟩
        split <;> simp_all
      · split
        · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl, h5⟩
    | _ => exact ⟨h1, h2, h3, h4, h5⟩

/-- ESTABLISHED does not read the Agreed parameters. -/
theorem established_agreed (a b : Agreed) (p : List Event) :
    established a p = established b p := by
  unfold established
  rw [(sndState_seq_agreed a b p).2.2.2.1]

/-- A log not ESTABLISHED was not ESTABLISHED at any earlier point. -/
theorem established_take_false (a : Agreed) (tr : List (Entry Msg)) (i : Nat)
    (h : established a (proj tr) = false) : established a (proj (tr.take i)) = false := by
  cases he : established a (proj (tr.take i))
  · rfl
  · have := established_append a (proj (tr.take i)) (proj (tr.drop i)) he
    rw [← TcpLayerTopDataRfc.proj_append, List.take_append_drop, h] at this
    cases this

/-- **A log with no congestion state in force at any point** holds every closure: each
trigger needs one but an expiry's `cwndTim`, which needs ESTABLISHED at the expiry. -/
theorem _root_.TcpLayerTopInv.StreamClosed.of_noCong {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} (h : ∀ j, congestionNow (tr.take j) = none)
    (hnest : ∀ i t, tr[i]? = some (.timerExpired t) → established a (proj (tr.take i)) = false) :
    StreamClosed net? a tr := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ _ _ _ _ _ pc hpc; rw [h] at hpc; cases hpc
  · intro i _ _ _ pc hpc; rw [h] at hpc; cases hpc
  · intro i _ _ pc _ _ _ _ _ _ hpc; rw [h] at hpc; cases hpc
  · intro i _ _ pc _ hpc; rw [h] at hpc; cases hpc
  · intro i _ _ pc _ _ _ _ _ _ _ hpc; rw [h] at hpc; cases hpc
  · intro i _ _ _ hcs; rw [h] at hcs; cases hcs
  · intro i t hi hest; rw [hnest i t hi] at hest; cases hest

/-- `of_noCong`'s expiry premise from the log not being ESTABLISHED. -/
theorem noEstTim_of_not_established {a : Agreed} {tr : List (Entry Msg)}
    (h : established a (proj tr) = false) :
    ∀ i t, tr[i]? = some (.timerExpired t) → established a (proj (tr.take i)) = false :=
  fun i _ _ => established_take_false a tr i h

theorem congestionNow_snoc_quiet' {M : Type} (tr : List (Entry M)) (e : Entry M)
    (hnc : ∀ t c, e ≠ .congestion t c) (hnr : ∀ t c, e ≠ .idleRestart t c) :
    congestionNow (tr ++ [e]) = congestionNow tr := by
  unfold congestionNow
  rw [List.reverse_append]
  cases e <;> first | exact absurd rfl (hnc _ _) | exact absurd rfl (hnr _ _) | rfl

theorem congestionNow_append_none {M : Type} {tr es : List (Entry M)} (h : congestionNow tr = none)
    (hes : ∀ e ∈ es, (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c)) :
    congestionNow (tr ++ es) = none := by
  induction es using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton es e ih =>
    have he := hes e (by simp)
    rw [← List.append_assoc, congestionNow_snoc_quiet' _ _ he.1 he.2]
    exact ih (fun e' he' => hes e' (List.mem_append_left _ he'))

theorem take_len_add {α : Type} (tr sfx : List α) (j : Nat) :
    (tr ++ sfx).take (tr.length + j) = tr ++ sfx.take j := by
  induction tr with
  | nil => simp
  | cons x xs ih => simp [Nat.succ_add, ih]

/-- The burst of an arrival that establishes the connection (`estBurst`: the arrival, an RTT
sample, the first congestion record, an urgent report) after a log with no congestion state. -/
theorem _root_.TcpLayerTopInv.StreamClosed.estBurst {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} {x : Rx} {m : RecvMore} {rtt : Option Nat} {cg : CongestionVars}
    {urg : Option Nat} (hnone : ∀ j, congestionNow (tr.take j) = none)
    (htw : twLive a (proj tr) = false) (hnest : established a (proj tr) = false) :
    StreamClosed net? a (tr ++ TcpLayerTopHandshakeEstRxTrace.estBurst Msg x m rtt cg urg) := by
  have h0 : congestionNow tr = none := by
    have := hnone tr.length; rwa [List.take_length] at this
  refine (StreamClosed.of_noCong hnone (noEstTim_of_not_established hnest)).append_ok ?_
    (fun h => by rw [htw] at h; cases h)
  intro j e hj
  rw [take_len_add]
  cases rtt <;> cases urg <;>
    simp only [TcpLayerTopHandshakeEstRxTrace.estBurst, List.nil_append, List.cons_append,
      List.append_nil] at hj ⊢ <;>
    (rcases j with _ | _ | _ | _ | j <;> simp at hj) <;>
    first
    | (right; left; subst hj; trivial)
    | (left; subst hj; exact ⟨congestionNow_append_none h0 (by simp), fun _ h => by cases h⟩)

/-- **An RTO backoff's entries keep `StreamClosed`** when its congestion record is followed by
`.cwndReduced` whenever ECT was sent (`hcr`), and an expiry the closures count (ESTABLISHED,
something outstanding, not the lone zero-window probe) logs its cut to at most SMSS (`htim`)
and, once ECT was sent, its `.cwndReduced` (`hcwt`) (`rtoEntries`: both need no persist probe;
the record needs ESTABLISHED, the CWR record ECT sent). -/
theorem _root_.TcpLayerTopInv.StreamClosed.backoff {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} {t : Nat} {cong : Option CongestionVars} {cr na rep : Bool}
    (h : StreamClosed net? a tr) (hcr : cong.isSome = true → ectEver (proj tr) = true → cr = true)
    (htim : established a (proj tr) = true → (congestionNow tr).isSome = true →
      earliestOutstanding a (proj tr) ≠ none → onlyZeroWindowProbeOutstanding a (proj tr) = false →
      ∃ c, cong = some c ∧ c.cwnd ≤ c.smss ∧
        (resentByTimer a tr = false →
          c.ssthresh ≤ lossThresholdFor (cubicOn tr) (flightSize a (proj tr)) c.smss))
    (hcwt : established a (proj tr) = true → ectEver (proj tr) = true →
      earliestOutstanding a (proj tr) ≠ none → onlyZeroWindowProbeOutstanding a (proj tr) = false →
      cr = true) :
    StreamClosed net? a (tr ++ TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep) := by
  have hp : proj (tr ++ [Entry.timerExpired t]) = proj tr := by
    simp [proj, List.filterMap_append, Entry.event?]
  have hshape : (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)) =
      [(Entry.timerExpired t : Entry Msg)] ++ (match cong with | some c => [Entry.congestion t c] | none => []) ++
      (if cr then [.wire (.cwndReduced t)] else []) ++
      (if na then [.negativeAdvice t] else []) ++
      (if rep then [.report t .excessiveRetransmission] else []) := by
    cases cong <;> rfl
  rw [hshape]
  refine h.append_ok ?_ (twLive_append a tr _ (by
    intro e he r hr
    cases e with
    | received x m' =>
      exfalso; cases cong <;> cases cr <;> cases na <;> cases rep <;> simp at he
    | wire w =>
      cases w <;> simp [Entry.event?] at hr
      exfalso; cases cong <;> cases cr <;> cases na <;> cases rep <;> simp at he
    | user t u => cases u <;> simp [Entry.event?] at hr
    | _ => simp [Entry.event?] at hr))
  intro j e hj
  rw [take_len_add]
  rcases j with _ | j
  · -- the expiry: its own records follow it
    have he : e = .timerExpired t := by
      cases cong <;> simp at hj <;> exact hj.symm
    subst he
    right; right; right; right; right
    refine ⟨t, rfl, fun hest hcs heo hz => ?_, fun hest hect heo hz => ?_⟩
    · simp only [take_len_add, List.take_zero, List.append_nil] at hest hcs heo hz ⊢
      obtain ⟨c, rfl, hcw, hss⟩ := htim hest hcs heo hz
      exact ⟨1, t, c, by omega, by simp, hcw, hss⟩
    · simp only [take_len_add, List.take_zero, List.append_nil] at hest hect heo hz
      have hc := hcwt hest hect heo hz
      subst hc
      cases cong
      · exact ⟨1, t, by omega, by simp⟩
      · exact ⟨2, t, by omega, by simp⟩
  cases cong with
  | none =>
    right; left
    cases cr <;> cases na <;> cases rep <;>
      simp at hj <;>
      (rcases j with _ | _ | _ | j <;> simp at hj) <;> subst hj <;> trivial
  | some c =>
    have hcr' := hcr rfl
    cases cr <;> cases na <;> cases rep <;>
      simp at hj ⊢ <;>
      (rcases j with _ | _ | _ | _ | j <;> simp at hj) <;> subst hj <;>
      first
      | (right; left; trivial)
      | (right; right; left; refine ⟨_, _, rfl, fun _ _ _ _ hect => ?_⟩
         rw [take_len_add] at hect; simp [hp] at hect
         first
         | exact absurd (hcr' hect) (by decide)
         | exact ⟨2, t, by omega, by simp⟩)

/-- A log with no congestion record and no idle restart holds every closure. -/
theorem _root_.TcpLayerTopInv.StreamClosed.of_noCongEntries {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)}
    (h : ∀ e ∈ tr, (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c))
    (hnt : ∀ e ∈ tr, ∀ t, e ≠ .timerExpired t) :
    StreamClosed net? a tr :=
  StreamClosed.of_noCong (fun j => by
    have := congestionNow_append_none (tr := ([] : List (Entry Msg))) (es := tr.take j) rfl
      (fun e he => h e (List.mem_of_mem_take he))
    simpa using this)
    (fun _ t hi => absurd rfl (hnt _ (List.mem_of_getElem? hi) t))

/-- One entry after a log with no congestion state in any prefix, under any Agreed. -/
theorem _root_.TcpLayerTopInv.StreamClosed.noCong_snoc {net? : Option Network} {a : Agreed}
    {tr : List (Entry Msg)} {e : Entry Msg} (hnone : ∀ j, congestionNow (tr.take j) = none)
    (htw : twLive a (proj tr) = true → twLive a (proj (tr ++ [e])) = true)
    (hnest : established a (proj tr) = false) :
    StreamClosed net? a (tr ++ [e]) := by
  refine (StreamClosed.of_noCong hnone (noEstTim_of_not_established hnest)).append_ok ?_ htw
  intro j e' hj
  rcases j with _ | j
  · rw [take_len_add, List.take_zero, List.append_nil]
    by_cases ht : ∃ t, e' = .timerExpired t
    · obtain ⟨t, rfl⟩ := ht
      right; right; right; right; right
      refine ⟨t, rfl, fun hest => ?_, fun hest => ?_⟩ <;>
        (simp only [List.take_zero, List.append_nil, take_len_add] at hest; rw [hnest] at hest;
         cases hest)
    · left
      refine ⟨?_, fun t h => ht ⟨t, h⟩⟩
      have := hnone tr.length; rwa [List.take_length] at this
  · simp at hj

/-- **An arrival and its reaction after a log with no congestion state in any prefix**, the
log not in TIME-WAIT: the arrival meets no congestion state, nor does the reaction's first
congestion record; the reaction's other entries are quiet and no idle restart. -/
theorem _root_.TcpLayerTopInv.StreamClosed.noCong_rx {net? : Option Network} {a : Agreed}
    {tr es : List (Entry Msg)} {x : Rx} {m : RecvMore}
    (hnone : ∀ j, congestionNow (tr.take j) = none) (htw : twLive a (proj tr) = false)
    (hnest : established a (proj tr) = false)
    (hq : ∀ e ∈ es, (∃ t c, e = .congestion t c) ∨
      (QuietEntry e ∧ ∀ t c, e ≠ .idleRestart t c))
    (hone : ∀ i t c, es[i]? = some (.congestion t c) →
      ∀ e ∈ es.take i, ∀ t' c', e ≠ .congestion t' c') :
    StreamClosed net? a (tr ++ .received x m :: es) := by
  have h0 : congestionNow tr = none := by
    have := hnone tr.length; rwa [List.take_length] at this
  refine (StreamClosed.of_noCong hnone (noEstTim_of_not_established hnest)).append_ok ?_
    (fun h => by rw [htw] at h; cases h)
  intro j e hj
  rw [take_len_add]
  rcases j with _ | j
  · left
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj
    exact ⟨by simpa using h0, fun _ h => by cases h⟩
  · simp only [List.getElem?_cons_succ] at hj
    rcases hq e (List.mem_of_getElem? hj) with ⟨t, c, rfl⟩ | ⟨hqe, _⟩
    · left
      refine ⟨?_, fun _ h => by cases h⟩
      rw [List.take_succ_cons,
        show tr ++ Entry.received x m :: es.take j = tr ++ ([Entry.received x m] ++ es.take j) by
          simp]
      apply congestionNow_append_none h0
      intro e' he'
      rcases List.mem_append.mp he' with he' | he'
      · rw [List.mem_singleton] at he'; subst he'
        exact ⟨fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩
      · refine ⟨hone j t c hj e' he', fun t' c' heq => ?_⟩
        subst heq
        rcases hq _ (List.mem_of_mem_take he') with ⟨_, _, h⟩ | ⟨_, hni⟩
        · cases h
        · exact hni t' c' rfl
    · right; left; exact hqe

/-- A setting call is neither a congestion record nor an idle restart. -/
theorem noCong_of_setting {e : Entry Msg} (h : e.setting = true) :
    (∀ t c, e ≠ .congestion t c) ∧ (∀ t c, e ≠ .idleRestart t c) := by
  cases e <;> simp_all [Entry.setting]

/-- **A step whose entries hold no trigger keeps `Obs.closures`.** -/
theorem closures_kept {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {sfx : List (Ev Msg)}
    (quiet : ∀ e ∈ entries sfx, QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept nm l inc l' sfx := by
  show StreamClosed (network inc.pair) inc.agreed (entries inc.log) →
    StreamClosed (network (TcpLayerTopFrame.Inc.appendOwn inc sfx).pair) inc.agreed
      (entries (TcpLayerTopFrame.Inc.appendOwn inc sfx).log)
  intro h
  rw [TcpLayerTopFrame.appendOwn_entries]
  exact h.append quiet

/-- One entry that is no trigger keeps `Obs.closures`. -/
theorem closures_kept_one {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (quiet : QuietEntry e) :
    TcpLayerTopFrame.Obs.closures.Kept nm l inc l' [.entry e] :=
  closures_kept (by
    intro e' he'
    have : entries [Ev.entry e] = [e] := rfl
    rw [this, List.mem_singleton] at he'
    subst he'
    exact quiet)

/-! ## The send fields

Each is the closure read off the log `tr` the send is appended to; the send's own premises are
not needed. The two ECN-Echo fields also take that `tr` is not in TIME-WAIT (`twLive`). -/

section Send
variable {M : Type} {net : Network} {a : Agreed} {tr : List (Entry Msg)}

theorem StreamClosed.congRec_new_ack (h : StreamClosed (some net) a tr) :
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') →
      acksNew a (proj (tr.take i)) r = true →
      inRecovery a (tr.take i) = true →
      (lossEpisode a (tr.take i)).1.isNone = true →
      ∀ pc, congestionNow (tr.take i) = some pc →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ pc.ssthresh :=
  fun i r m' _ hi hacks hrec hlep pc hpc => h.ack i r m' hi hacks hrec hlep pc hpc

theorem StreamClosed.congRec_new_pmtu (h : StreamClosed (some net) a tr) (rb : Usize)
    (key : Std.Array U8 32#usize) :
    ∀ i t limit, i < tr.length → tr[i]? = some (.wire (.pathMtuReduced t limit)) →
      ∀ pc, congestionNow (tr.take i) = some pc →
      smssCap (tcpLocalConfigOf rb key) net a (tr.take (i + 1)) < pc.smss →
      ∃ k t' c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t' c) :=
  fun i t limit _ hi pc hpc hcap => h.pmtu i t limit hi pc hpc net rb key rfl hcap

theorem StreamClosed.ecnResp_new (h : StreamClosed (some net) a tr)
    (htw : twLive a (proj tr) = false) :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → congestionNow (tr.take i) = some pc →
      reducedThisWindow a (tr.take i) = false →
      ∃ k t c, i < k ∧ k < tr.length ∧ tr[k]? = some (.congestion t c) ∧
        c.cwnd ≤ (if cubicOn (tr.take i) then max (7 * flightSize a (proj (tr.take i)) / 10) c.smss
          else max (pc.cwnd / 2) c.smss) ∧
        c.ssthresh ≤ lossThresholdFor (cubicOn (tr.take i)) (flightSize a (proj (tr.take i))) c.smss :=
  fun i r m' pc _ hi hact hece hest hmay hpc hred =>
    h.ecn i r m' pc hi hact hece hest htw hmay hpc hred

theorem StreamClosed.cwndRed_new_cong (h : StreamClosed (some net) a tr) :
    ∀ i t c pc, i < tr.length → tr[i]? = some (.congestion t c) →
      congestionNow (tr.take i) = some pc → (c.cwnd < pc.cwnd ∧ c.cwnd < pc.cwnd * c.smss / pc.smss) →
      isRecoveryDeflation a (tr.take i) = false → ectEver (proj (tr.take i)) = true →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t')) :=
  fun i t c pc _ hi hpc hlt hdef hect => h.cwndCong i t c pc hi hpc hlt hdef hect

theorem StreamClosed.cwndRed_new_ece (h : StreamClosed (some net) a tr)
    (htw : twLive a (proj tr) = false) :
    ∀ i r m' pc, i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → established a (proj (tr.take i)) = true →
      ecnMayMark (proj (tr.take i)) = true → ectEver (proj (tr.take i)) = true →
      congestionNow (tr.take i) = some pc →
      pc.cwnd ≤ pc.smss → reducedThisWindow a (tr.take i) = false →
      ∃ k t', i < k ∧ k < tr.length ∧ tr[k]? = some (.wire (.cwndReduced t')) :=
  fun i r m' pc _ hi hact hece hest hmay hect hpc hcw hred =>
    h.cwndEce i r m' pc hi hact hece hest htw hmay hect hpc hcw hred

end Send

end TcpLayerTopStreamClosed
