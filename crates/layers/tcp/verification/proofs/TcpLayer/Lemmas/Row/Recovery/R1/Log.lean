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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Loss.Host.RecReadsSnocLastCwndReduced
import TcpLayer.Lemmas.Handshake.Tick.Trace.CongestionNowNoneOfNotEstablished
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.R1
import TcpLayer.Lemmas.Row.Recovery.Retx
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.SynRetryHistoryAfterBackoff

/-!
# The log side of the R1 row facts

What the R1 row facts (`TcpLayerTopRowRecoveryR1`) read off the log, and how each reading
carries across appended entries:

* `retransmissionTimeouts` never grows across an entry that is no timer expiry.
* `AdviceSince`: negative advice after the last stream send of a position (the conclusion of
  `R1Advice`). It carries across entries that are no sends and across a send that does not
  occupy the position; a burst that logs negative advice and sends nothing gives it.
* `ReportInStall`: the excessive-retransmission report of the stall (the conclusion of
  `R1Report`). It carries across entries that are no timer expiry and keep the stall
  (`sameR1Stall`), and quiet entries keep the stall.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowRecovery

/-! ## The timeout count -/

/-- An entry that is no timer expiry adds no counted timeout. -/
theorem retransmissionTimeouts_snoc_le (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (y : UInt32) (nt : ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ [e]) y ≤ retransmissionTimeouts a tr y := by
  by_cases hr : ∃ r m, e = .received r m
  · obtain ⟨r, m, rfl⟩ := hr
    rw [retransmissionTimeouts_snoc_received]
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · exact Nat.le_refl _
  · rw [retransmissionTimeouts_snoc_other a tr y e nt (fun r m h => hr ⟨r, m, h⟩)]
    split
    · exact Nat.zero_le _
    · exact Nat.le_refl _

/-- Entries that are no timer expiries add no counted timeout. -/
theorem retransmissionTimeouts_append_le (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32)
    (nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t) :
    retransmissionTimeouts a (tr ++ es) y ≤ retransmissionTimeouts a tr y := by
  induction es generalizing tr with
  | nil => simp
  | cons e es ih =>
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp]
    exact Nat.le_trans (ih (tr ++ [e]) (fun x hx => nt x (List.mem_cons_of_mem e hx)))
      (retransmissionTimeouts_snoc_le a tr e y (nt e List.mem_cons_self))

/-! ## Negative advice since the last send of a position -/

private theorem adviceSince_old {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : AdviceSince a tr y) {i : Nat} {s : Tx} {n : SendMore} (hlt : i < tr.length)
    (hi : (tr ++ es)[i]? = some (.sent s n))
    (hss : streamSend a (proj ((tr ++ es).take i)) s.seg = true) (hocc : occupies s.seg y = true)
    (hmid : ∀ k, i < k → k < (tr ++ es).length → ∀ w o, (tr ++ es)[k]? = some (.sent w o) →
      streamSend a (proj ((tr ++ es).take k)) w.seg = true → occupies w.seg y = false) :
    ∃ k t, i < k ∧ k < (tr ++ es).length ∧ (tr ++ es)[k]? = some (.negativeAdvice t) := by
  rw [List.getElem?_append_left hlt] at hi
  rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hss
  obtain ⟨k, t, hik, hk, hadv⟩ := h i s n hi hss hocc (fun k hik hk w o hw hsw =>
    hmid k hik (by rw [List.length_append]; omega) w o
      (by rw [List.getElem?_append_left hk]; exact hw)
      (by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hsw))
  exact ⟨k, t, hik, by rw [List.length_append]; omega,
    by rw [List.getElem?_append_left hk]; exact hadv⟩

/-- Entries that are no sends keep it. -/
theorem AdviceSince.append_nosend {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : AdviceSince a tr y) (ns : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) :
    AdviceSince a (tr ++ es) y := by
  intro i s n hi hss hocc hmid
  have hlt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
    exact ns _ (List.mem_of_getElem? hi) s n rfl
  exact adviceSince_old h hlt hi hss hocc hmid

/-- A send that is no stream send of `y` keeps it. -/
theorem AdviceSince.snoc_sent {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {x : Tx}
    {m : SendMore} (h : AdviceSince a tr y)
    (no : streamSend a (proj tr) x.seg = true → occupies x.seg y = false) :
    AdviceSince a (tr ++ [.sent x m]) y := by
  intro i s n hi hss hocc hmid
  have hle : i < tr.length + 1 := by
    have := (List.getElem?_eq_some_iff.mp hi).1; simpa using this
  by_cases hlt : i < tr.length
  · exact adviceSince_old h hlt hi hss hocc hmid
  · have he : i = tr.length := by omega
    subst he
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.sent.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at hss
    rw [no hss] at hocc
    cases hocc

/-- Entries that send nothing and log negative advice give it. -/
theorem AdviceSince.of_advice {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32} {t : Nat}
    (ns : ∀ e ∈ es, ∀ s n, e ≠ .sent s n) (adv : Entry.negativeAdvice t ∈ es) :
    AdviceSince a (tr ++ es) y := by
  intro i s n hi _ _ _
  have hlt : i < tr.length := by
    by_contra hge
    rw [List.getElem?_append_right (Nat.le_of_not_lt hge)] at hi
    exact ns _ (List.mem_of_getElem? hi) s n rfl
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp adv
  have hkl := (List.getElem?_eq_some_iff.mp hk).1
  refine ⟨tr.length + k, t, by omega, by rw [List.length_append]; omega, ?_⟩
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact hk

/-- No stream send of `y` in the log: nothing to follow. -/
theorem AdviceSince.of_unsent {a : Agreed} {tr : List (Entry Msg)} {y : UInt32}
    (h : ∀ i s n, tr[i]? = some (.sent s n) →
      streamSend a (proj (tr.take i)) s.seg = true → occupies s.seg y = false) :
    AdviceSince a tr y :=
  fun i s n hi hss hocc _ => by rw [h i s n hi hss] at hocc; cases hocc

/-! ## The stall -/

theorem sameR1Stall_lt {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {k j : Nat}
    (h : sameR1Stall a tr y k j) : k < j := h.elim (·.1) (·.1)

/-- A stall running to `j` runs to every earlier index past its start. -/
theorem sameR1Stall_shrink {a : Agreed} {tr : List (Entry Msg)} {y : UInt32} {k j j' : Nat}
    (hk : k < j') (hj : j' ≤ j) (h : sameR1Stall a tr y k j) : sameR1Stall a tr y k j' := by
  rcases h with ⟨_, st, win⟩ | ⟨_, ⟨o, ho, hseq, act⟩, win⟩
  · refine Or.inl ⟨hk, fun l hkl hlj => ?_, fun l r m hkl hlj => win l r m hkl (by omega)⟩
    obtain ⟨h1, h2⟩ := st l hkl (by omega)
    obtain ⟨_, h3⟩ := st j' (by omega) hj
    exact ⟨h1, h2.trans h3.symm⟩
  · exact Or.inr ⟨hk, ⟨o, ho, hseq, fun l hkl hlj => act l hkl (by omega)⟩,
      fun l r m hkl hlj => win l r m hkl (by omega)⟩

private theorem quiet_not_received {e : Entry Msg} (q : Quiet e) : ∀ x m, e ≠ .received x m := by
  intro x m h
  subst h
  rcases q.1 with h | ⟨t, h⟩
  · simp [Entry.event?] at h
  · cases h

/-- Entries that leave the sender's sequence state, the deferred origin, the oldest RTO
position and its clock as they were, none of them a processed acknowledgment. -/
structure Calm (a : Agreed) (tr es : List (Entry Msg)) : Prop where
  snd : ∀ n, sndState a (proj (tr ++ es.take n)) = sndState a (proj tr)
  norx : ∀ e ∈ es, ∀ x m, e = .received x m →
    ¬ (x.seg.header.flags.ack = true ∧ x.d.action = .process)
  origin : ∀ n, deferredRtoOrigin a (tr ++ es.take n) = deferredRtoOrigin a tr
  pos : ∀ y, earliestRtoPosition a tr = some y → ∀ n,
    earliestRtoPosition a (tr ++ es.take n) = some y ∧
      ordinaryRtoStallSince a (tr ++ es.take n) y = ordinaryRtoStallSince a tr y

/-- Quiet entries are calm. -/
theorem Calm.of_quiet {a : Agreed} {tr es : List (Entry Msg)} (q : ∀ e ∈ es, Quiet e) :
    Calm a tr es := by
  have qt : ∀ n, ∀ e ∈ es.take n, Quiet e := fun n e he => q e (List.mem_of_mem_take he)
  exact ⟨fun n => sndState_append_quiet a tr _ (qt n),
    fun e he x m h _ => quiet_not_received (q e he) x m h,
    fun n => append_quiet_of_snoc _ (deferredRtoOrigin_snoc_quiet a) _ _ (qt n),
    fun y hpos n => ⟨(rto_append_quiet a tr _ (qt n) y hpos).1,
      (rto_append_quiet a tr _ (qt n) y hpos).2.1⟩⟩

theorem proj_snoc_timer' (tr : List (Entry Msg)) (t : Nat) :
    proj (tr ++ [.timerExpired t]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

/-- A timer expiry and quiet entries after it are calm. -/
theorem Calm.timer {a : Agreed} {tr es : List (Entry Msg)} {t : Nat} (q : ∀ e ∈ es, Quiet e) :
    Calm a tr (.timerExpired t :: es) := by
  have c := Calm.of_quiet (a := a) (tr := tr ++ [.timerExpired t]) q
  have shape : ∀ n, tr ++ (Entry.timerExpired t :: es).take (n + 1) =
      (tr ++ [.timerExpired t]) ++ es.take n := fun n => by simp
  refine ⟨fun n => ?_, fun e he x m h => ?_, fun n => ?_, fun y hpos n => ?_⟩
  · cases n with
    | zero => simp
    | succ n => rw [shape, c.snd, proj_snoc_timer']
  · rcases List.mem_cons.mp he with rfl | he
    · cases h
    · exact fun _ => quiet_not_received (q e he) x m h
  · cases n with
    | zero => simp
    | succ n => rw [shape, c.origin, deferredRtoOrigin_snoc_timer]
  · cases n with
    | zero => simpa using hpos
    | succ n =>
      have hpos1 : earliestRtoPosition a (tr ++ [.timerExpired t]) = some y := by
        rw [earliestRtoPosition_snoc_timer]; exact hpos
      rw [shape]
      exact ⟨(c.pos y hpos1 n).1,
        (c.pos y hpos1 n).2.trans (ordinaryRtoStallSince_snoc_timer a tr t y hpos)⟩

theorem take_late (tr es : List (Entry Msg)) (l : Nat) (hl : tr.length ≤ l) :
    (tr ++ es).take l = tr ++ es.take (l - tr.length) := by
  rw [List.take_append, List.take_of_length_le hl]

/-- One entry that keeps the sender's sequence state, the deferred origin and the oldest RTO
position with its clock, and is no processed acknowledgment, is calm. -/
theorem Calm.single {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg}
    (snd : sndState a (proj (tr ++ [e])) = sndState a (proj tr))
    (rx : ∀ x m, e = .received x m → ¬ (x.seg.header.flags.ack = true ∧ x.d.action = .process))
    (origin : deferredRtoOrigin a (tr ++ [e]) = deferredRtoOrigin a tr)
    (pos : ∀ y, earliestRtoPosition a tr = some y →
      earliestRtoPosition a (tr ++ [e]) = some y ∧
        ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y) :
    Calm a tr [e] := by
  have take : ∀ n, [e].take n = [] ∨ [e].take n = [e] := by
    intro n; cases n <;> simp
  refine ⟨fun n => ?_, fun e' he x m h => ?_, fun n => ?_, fun y hpos n => ?_⟩
  · rcases take n with h | h <;> rw [h]
    · simp
    · exact snd
  · rw [List.mem_singleton] at he
    subst he
    exact rx x m h
  · rcases take n with h | h <;> rw [h]
    · simp
    · exact origin
  · rcases take n with h | h <;> rw [h]
    · simpa using hpos
    · exact pos y hpos

/-- Calm entries keep a stall that runs to the end of the log. -/
theorem sameR1Stall_append_calm {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32} {k : Nat}
    (c : Calm a tr es) (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ es) y k (tr ++ es).length := by
  have hlen : (tr ++ es).length = tr.length + es.length := List.length_append
  have noRx : ∀ l r m, tr.length ≤ l → (tr ++ es)[l]? = some (.received r m) →
      r.seg.header.flags.ack = true → r.d.action = .process → False := by
    intro l r m hl hget hack hproc
    rw [List.getElem?_append_right hl] at hget
    exact c.norx _ (List.mem_of_getElem? hget) r m rfl ⟨hack, hproc⟩
  rcases h with ⟨hkj, st, win⟩ | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · refine Or.inl ⟨by omega, fun l hkl hlj => ?_, fun l r m hkl hlj hget => ?_⟩
    · have full : sndState a (proj ((tr ++ es).take (tr ++ es).length)) = sndState a (proj tr) := by
        have full0 := c.snd es.length
        rw [List.take_length] at full0
        rw [List.take_length]
        exact full0
      have old := st tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)
      rw [List.take_length] at old
      rw [full]
      by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        obtain ⟨h1, h2⟩ := st l hkl hle
        rw [List.take_length] at h2
        exact ⟨h1, h2⟩
      · rw [take_late tr es l (by omega), c.snd]
        exact ⟨old.1, rfl⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact fun hack hproc => (noRx l r m (by omega) hget hack hproc).elim
  · have pos : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [take_late tr es l (by omega)]
        exact ⟨(c.pos y pos _).1, (c.pos y pos _).2.trans clock⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact fun hack hproc => (noRx l r m (by omega) hget hack hproc).elim

/-- One entry that keeps SND.UNA and `y` outstanding, the oldest RTO position with its clock,
and is no processed acknowledgment keeps a stall that runs to the end of the log (the sender's
other state, such as the peer's window, may change). -/
theorem sameR1Stall_snoc_keep {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg} {y : UInt32}
    {k : Nat}
    (una : outstanding (sndState a (proj tr)) y = true →
      (sndState a (proj (tr ++ [e]))).una = (sndState a (proj tr)).una)
    (out : outstanding (sndState a (proj tr)) y = true →
      outstanding (sndState a (proj (tr ++ [e]))) y = true)
    (norx : ∀ r m, e = .received r m → ¬ (r.seg.header.flags.ack = true ∧ r.d.action = .process))
    (pos : earliestRtoPosition a tr = some y →
      earliestRtoPosition a (tr ++ [e]) = some y ∧
        ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
  have last : ∀ l, tr.length < l → l ≤ (tr ++ [e]).length → (tr ++ [e]).take l = tr ++ [e] := by
    intro l h1 h2
    rw [List.take_of_length_le (by omega)]
  have noRx : ∀ l r m, tr.length ≤ l → (tr ++ [e])[l]? = some (.received r m) →
      r.seg.header.flags.ack = true → r.d.action = .process → False := by
    intro l r m hl hget hack hproc
    rw [List.getElem?_append_right hl] at hget
    have mem := List.mem_of_getElem? hget
    rw [List.mem_singleton] at mem
    exact norx r m mem.symm ⟨hack, hproc⟩
  have win' : ∀ l r m, l < (tr ++ [e]).length → tr.length ≤ l →
      (tr ++ [e])[l]? = some (.received r m) → r.seg.header.flags.ack = true →
      r.d.action = .process → False := fun l r m _ hl hget => noRx l r m hl hget
  rcases h with ⟨hkj, st, win⟩ | ⟨hkj, ⟨o, ho, hseq, act⟩, win⟩
  · have old := st tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)
    rw [List.take_length] at old
    refine Or.inl ⟨by omega, fun l hkl hlj => ?_, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_length]
      by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        obtain ⟨h1, h2⟩ := st l hkl hle
        rw [List.take_length] at h2
        exact ⟨h1, h2.trans (una old.1).symm⟩
      · rw [last l (by omega) hlj]
        exact ⟨out old.1, rfl⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact fun hack hproc => (win' l r m hlj (by omega) hget hack hproc).elim
  · have pos0 : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [last l (by omega) hlj]
        exact ⟨(pos pos0).1, (pos pos0).2.trans clock⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact win l r m hkl hlt hget
      · exact fun hack hproc => (win' l r m hlj (by omega) hget hack hproc).elim

/-- One entry that keeps SND.UNA and `y` outstanding and the oldest RTO position with its clock,
and is a processed acknowledgment only outside the zero-window regime (before and after it),
keeps a stall that runs to the end of the log. -/
theorem sameR1Stall_snoc_win {a : Agreed} {tr : List (Entry Msg)} {e : Entry Msg} {y : UInt32}
    {k : Nat}
    (una : outstanding (sndState a (proj tr)) y = true →
      (sndState a (proj (tr ++ [e]))).una = (sndState a (proj tr)).una)
    (out : outstanding (sndState a (proj tr)) y = true →
      outstanding (sndState a (proj (tr ++ [e]))) y = true)
    (win : ∀ r m, e = .received r m → r.seg.header.flags.ack = true → r.d.action = .process →
      zeroWindowRegime a (proj tr) = false ∧ zeroWindowRegime a (proj (tr ++ [e])) = false)
    (pos : earliestRtoPosition a tr = some y →
      earliestRtoPosition a (tr ++ [e]) = some y ∧
        ordinaryRtoStallSince a (tr ++ [e]) y = ordinaryRtoStallSince a tr y)
    (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ [e]) y k (tr ++ [e]).length := by
  have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
  have last : ∀ l, tr.length < l → l ≤ (tr ++ [e]).length → (tr ++ [e]).take l = tr ++ [e] := by
    intro l h1 h2
    rw [List.take_of_length_le (by omega)]
  have newWin : ∀ l r m, l < (tr ++ [e]).length → tr.length ≤ l →
      (tr ++ [e])[l]? = some (.received r m) → r.seg.header.flags.ack = true →
      r.d.action = .process →
      zeroWindowRegime a (proj ((tr ++ [e]).take l)) = false ∧
        zeroWindowRegime a (proj ((tr ++ [e]).take (l + 1))) = false := by
    intro l r m hlj hl hget hack hproc
    have heq : l = tr.length := by omega
    subst heq
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hget
    have mem : e = .received r m := by simpa using hget
    have t0 : (tr ++ [e]).take tr.length = tr := by simp
    have t1 : (tr ++ [e]).take (tr.length + 1) = tr ++ [e] := by simp
    rw [t0, t1]
    exact win r m mem hack hproc
  rcases h with ⟨hkj, st, winOld⟩ | ⟨hkj, ⟨o, ho, hseq, act⟩, winOld⟩
  · have old := st tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)
    rw [List.take_length] at old
    refine Or.inl ⟨by omega, fun l hkl hlj => ?_, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_length]
      by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        obtain ⟨h1, h2⟩ := st l hkl hle
        rw [List.take_length] at h2
        exact ⟨h1, h2.trans (una old.1).symm⟩
      · rw [last l (by omega) hlj]
        exact ⟨out old.1, rfl⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact winOld l r m hkl hlt hget
      · exact newWin l r m hlj (by omega) hget
  · have pos0 : earliestRtoPosition a tr = some y := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).1
      rwa [List.take_length] at this
    have clock : ordinaryRtoStallSince a tr y = some o.time := by
      have := (act tr.length (Nat.le_of_lt hkj) (Nat.le_refl _)).2
      rwa [List.take_length] at this
    refine Or.inr ⟨by omega, ⟨o, ?_, hseq, fun l hkl hlj => ?_⟩, fun l r m hkl hlj hget => ?_⟩
    · rw [List.take_append_of_le_length (Nat.le_of_lt hkj)]
      exact ho
    · by_cases hle : l ≤ tr.length
      · rw [List.take_append_of_le_length hle]
        exact act l hkl hle
      · rw [last l (by omega) hlj]
        exact ⟨(pos pos0).1, (pos pos0).2.trans clock⟩
    · by_cases hlt : l < tr.length
      · rw [List.getElem?_append_left hlt] at hget
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt),
          List.take_append_of_le_length (Nat.succ_le_of_lt hlt)]
        exact winOld l r m hkl hlt hget
      · exact newWin l r m hlj (by omega) hget

/-- What a backoff logs after the expiry. -/
def backoffTail (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) : List (Entry Msg) :=
  (match cong with | some c => [Entry.congestion t c] | none => []) ++
    (if cr then [.wire (.cwndReduced t)] else []) ++
    (if na then [.negativeAdvice t] else []) ++
    (if rep then [.report t .excessiveRetransmission] else [])

theorem backoff_shape (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    (TcpLayerTopTimersRtoRfc.rtoBackoffEntries t cong cr na rep : List (Entry Msg)) =
      .timerExpired t :: backoffTail t cong cr na rep := by
  cases cong <;> rfl

theorem backoffTail_quiet (t : Nat) (cong : Option CongestionVars) (cr na rep : Bool) :
    ∀ e ∈ backoffTail t cong cr na rep, Quiet e := by
  intro e he
  simp only [backoffTail, List.mem_append] at he
  rcases he with ((h1 | h2) | h3) | h4
  · cases cong with
    | none => simp at h1
    | some c =>
      simp at h1
      subst h1
      exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · split at h2 <;> simp at h2
    subst h2
    exact ⟨Or.inr ⟨t, rfl⟩, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · split at h3 <;> simp at h3
    subst h3
    exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩
  · split at h4 <;> simp at h4
    subst h4
    exact ⟨Or.inl rfl, fun _ => nofun, fun _ _ _ => nofun, fun _ _ => nofun⟩

/-- Quiet entries keep a stall that runs to the end of the log. -/
theorem sameR1Stall_append_quiet (a : Agreed) (tr es : List (Entry Msg)) (y : UInt32) (k : Nat)
    (q : ∀ e ∈ es, Quiet e) (h : sameR1Stall a tr y k tr.length) :
    sameR1Stall a (tr ++ es) y k (tr ++ es).length :=
  sameR1Stall_append_calm (Calm.of_quiet q) h

/-- A stall that is running at the end of the log, read from an index among calm entries
appended to it: `y` is outstanding, or the first segment at `y` is held with its clock. -/
theorem sameR1Stall_tail {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32} {j : Nat}
    (c : Calm a tr es)
    (run : outstanding (sndState a (proj tr)) y = true ∨
      ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y ∧
        earliestRtoPosition a tr = some y ∧ ordinaryRtoStallSince a tr y = some o.time)
    (hj : tr.length ≤ j) (hlt : j < (tr ++ es).length) :
    sameR1Stall a (tr ++ es) y j (tr ++ es).length := by
  have noRx : ∀ l r m, j ≤ l → (tr ++ es)[l]? = some (.received r m) →
      r.seg.header.flags.ack = true → r.d.action = .process → False := by
    intro l r m hl hget hack hproc
    rw [List.getElem?_append_right (by omega)] at hget
    exact c.norx _ (List.mem_of_getElem? hget) r m rfl ⟨hack, hproc⟩
  rcases run with out | ⟨o, ho, hseq, pos, clock⟩
  · refine Or.inl ⟨hlt, fun l hkl _ => ?_,
      fun l r m hkl _ hget hack hproc => (noRx l r m hkl hget hack hproc).elim⟩
    rw [take_late tr es l (by omega), c.snd, take_late tr es _ (by omega), c.snd]
    exact ⟨out, rfl⟩
  · refine Or.inr ⟨hlt, ⟨o, ?_, hseq, fun l hkl _ => ?_⟩,
      fun l r m hkl _ hget hack hproc => (noRx l r m hkl hget hack hproc).elim⟩
    · rw [take_late tr es j hj, c.origin]
      exact ho
    · rw [take_late tr es l (by omega)]
      exact ⟨(c.pos y pos _).1, (c.pos y pos _).2.trans clock⟩

/-- The oldest RTO position is outstanding, or it is the first segment held with its clock. -/
theorem rto_running (a : Agreed) (tr : List (Entry Msg)) (y : UInt32)
    (hpos : earliestRtoPosition a tr = some y) :
    outstanding (sndState a (proj tr)) y = true ∨
      ∃ o, deferredRtoOrigin a tr = some o ∧ o.seq = y ∧
        ordinaryRtoStallSince a tr y = some o.time := by
  cases hout : earliestOutstanding a (proj tr) with
  | some z =>
    have hz : z = y := by
      simp only [earliestRtoPosition, hout, Option.some_or] at hpos
      exact Option.some.inj hpos
    subst hz
    exact Or.inl (TcpLayerTopHandshakeTickTrace.outstanding_of_earliestOutstanding hout)
  | none =>
    simp only [earliestRtoPosition, hout, Option.none_or] at hpos
    obtain ⟨o, ho, hseq⟩ := Option.map_eq_some_iff.mp hpos
    refine Or.inr ⟨o, ho, hseq, ?_⟩
    unfold ordinaryRtoStallSince
    rw [ho]
    simp [Option.filter, hseq]

/-! ## The report of the stall -/

/-- Entries that keep the stall keep its report, when each expiry among them that is in the
stall and reached R1 with reports on has the report in the stall (`new`). -/
theorem ReportInStall.append_with {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : ReportInStall a tr y)
    (ext : ∀ k, sameR1Stall a tr y k tr.length →
      sameR1Stall a (tr ++ es) y k (tr ++ es).length)
    (new : ∀ k₀ t₀, tr.length ≤ k₀ → (tr ++ es)[k₀]? = some (.timerExpired t₀) →
      reached a ((tr ++ es).take (k₀ + 1)) y t₀
        (thresholds tcpEndpointConfig a ((tr ++ es).take (k₀ + 1)) y).1 = true →
      reportsOn tcpEndpointConfig ((tr ++ es).take k₀) = true →
      ∃ k t, sameR1Stall a (tr ++ es) y k (tr ++ es).length ∧
        reached a ((tr ++ es).take k) y t
          (thresholds tcpEndpointConfig a ((tr ++ es).take k) y).1 = true ∧
        (tr ++ es)[k]? = some (.report t .excessiveRetransmission)) :
    ReportInStall a (tr ++ es) y := by
  intro k₀ t₀ stall timer hit on
  by_cases hlt : k₀ < tr.length
  · have same : (tr ++ es).take tr.length = tr.take tr.length := by simp
    have st0 : sameR1Stall a tr y k₀ tr.length :=
      sameR1Stall_of_take_eq a (tr ++ es) tr y k₀ tr.length same
        (sameR1Stall_shrink hlt (by simp) stall)
    rw [List.getElem?_append_left hlt] at timer
    rw [List.take_append_of_le_length (Nat.succ_le_of_lt hlt)] at hit
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at on
    obtain ⟨k, t, st, hr, rep⟩ := h k₀ t₀ st0 timer hit on
    have hk := sameR1Stall_lt st
    exact ⟨k, t, ext k st, by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
      by rw [List.getElem?_append_left hk]; exact rep⟩
  · exact new k₀ t₀ (Nat.le_of_not_lt hlt) timer hit on

/-- Entries that are no timer expiry and keep the stall keep its report. -/
theorem ReportInStall.append {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : ReportInStall a tr y) (nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (ext : ∀ k, sameR1Stall a tr y k tr.length →
      sameR1Stall a (tr ++ es) y k (tr ++ es).length) :
    ReportInStall a (tr ++ es) y :=
  h.append_with ext (fun k₀ t₀ hge timer _ _ => by
    rw [List.getElem?_append_right hge] at timer
    exact absurd rfl (nt _ (List.mem_of_getElem? timer) t₀))

/-- Quiet entries keep the stall's report. -/
theorem ReportInStall.append_quiet {a : Agreed} {tr es : List (Entry Msg)} {y : UInt32}
    (h : ReportInStall a tr y) (q : ∀ e ∈ es, Quiet e) : ReportInStall a (tr ++ es) y :=
  h.append (fun e he => (q e he).2.1) (fun k => sameR1Stall_append_quiet a tr es y k q)

/-- No expiry of the log is in the stall: nothing to report. -/
theorem ReportInStall.of_fresh {a : Agreed} {tr : List (Entry Msg)} {y : UInt32}
    (h : ∀ k₀ t₀, tr[k₀]? = some (.timerExpired t₀) → ¬ sameR1Stall a tr y k₀ tr.length) :
    ReportInStall a tr y := fun k₀ t₀ st tm _ _ => absurd st (h k₀ t₀ tm)

/-! ## The row facts across quiet entries -/

private theorem proj_snoc_none' (tr : List (Entry Msg)) (e : Entry Msg) (h : e.event? = none) :
    proj (tr ++ [e]) = proj tr := by
  unfold proj
  rw [List.filterMap_append]
  simp [h]

private theorem proj_snoc_cwnd' (tr : List (Entry Msg)) (t : Nat) :
    proj (tr ++ [.wire (.cwndReduced t)]) = proj tr ++ [.cwndReduced t] := by
  unfold proj
  rw [List.filterMap_append]
  simp [Entry.event?]

theorem probesAnswered_snoc_quiet' (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) : probesAnswered a (proj (tr ++ [e])) = probesAnswered a (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · rw [proj_snoc_none' tr e h]
  · rw [proj_snoc_cwnd', TcpLayerTopDataProcRetransObs.probesAnswered_snoc_cwndReduced]

theorem peerSyn_snoc_quiet' (tr : List (Entry Msg)) (e : Entry Msg) (q : Quiet e) :
    peerSyn (proj (tr ++ [e])) = peerSyn (proj tr) := by
  rcases q.1 with h | ⟨t, rfl⟩
  · rw [proj_snoc_none' tr e h]
  · rw [proj_snoc_cwnd', TcpLayerTopDataRfcLossHost.peerSyn_snoc_cwndReduced]

/-- R1 of this host is three counted timeouts, for the SYN and for data. -/
theorem r1_threshold (a : Agreed) (tr : List (Entry Msg)) (y : UInt32) :
    (thresholds tcpEndpointConfig a tr y).1 = .timeouts 3 := by
  unfold thresholds
  dsimp only
  split <;> rfl

variable {Bf Rn : Type}

/-- Quiet entries keep the advice clause of a row that keeps the parts it reads. -/
theorem R1Advice.append_quiet {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : R1Advice row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (may : MaySendUna row' → MaySendUna row) (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e) :
    R1Advice row' inc' := by
  intro f nx cnt pa nsa
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  rw [agreed, log, hy] at cnt
  rw [agreed, log, hy]
  refine (h (four f) (may nx) (cnt.trans (retransmissionTimeouts_append_le inc.agreed (entries inc.log) es
    (r1Pos row) fun e he => (quiet e he).2.1)) ?_ ?_).append_nosend (fun e he => (quiet e he).not_sent)
  · have e : probesAnswered inc'.agreed (proj (entries inc'.log)) =
        probesAnswered inc.agreed (proj (entries inc.log)) := by
      rw [agreed, log, append_quiet_of_snoc (fun tr => probesAnswered inc.agreed (proj tr))
        (probesAnswered_snoc_quiet' inc.agreed) _ _ quiet]
    exact e.symm.trans pa
  · intro s
    refine nsa ⟨by rw [una, iss]; exact s.1, by rw [iss, smax]; exact s.2.1, ?_, ?_⟩
    · change (peerSyn (proj (entries inc'.log))).isSome = true
      rw [log, append_quiet_of_snoc (fun tr => peerSyn (proj tr)) peerSyn_snoc_quiet' _ _ quiet]
      exact s.2.2.1
    · change (ourSyns (proj (entries inc'.log))).any (·.isSynAck) = false
      rw [log, append_quiet_of_snoc (fun tr => ourSyns (proj tr)) ourSyns_snoc_quiet _ _ quiet]
      exact s.2.2.2

/-- **The quiet frame of the R1 facts.** A step that keeps the row parts they read and appends
only quiet entries keeps them. -/
theorem R1Row.append_quiet {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {es : List (Entry Msg)} (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (iss : row'.send.iss = row.send.iss)
    (una : row'.send.una = row.send.una) (smax : row'.send.max = row.send.max)
    (may : MaySendUna row' → MaySendUna row)
    (recover : row'.congestion.recover = row.congestion.recover)
    (recovery : row'.congestion.recovery = row.congestion.recovery)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ es) (quiet : ∀ e ∈ es, Quiet e)
    (advisedKept : (row'.send.una.val < row'.send.max.val ∨ row'.retrans.first_handoff = .Deferred) →
      row'.retrans.r1_advised = true → row'.settings.reports = .On →
      row.retrans.r1_advised = true ∧ row.settings.reports = .On)
    (clock : R1Clock row → R1Clock row') :
    R1Row row' inc' := by
  have hy : r1Pos row' = r1Pos row := by
    show UInt32.ofNat row'.send.una.val = UInt32.ofNat row.send.una.val
    rw [una]
  have nt : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t := fun e he => (quiet e he).2.1
  have count := retransmissionTimeouts_append_le inc.agreed (entries inc.log) es (r1Pos row) nt
  refine ⟨fun f lt pos => ?_, h.advice.append_quiet four iss una smax may agreed log quiet,
    fun f => ?_, fun f run adv on => ?_, clock h.clock⟩
  · rw [agreed, log, hy] at pos
    rw [una, recover, recovery]
    exact h.guard (four f) (by rw [← una, ← smax, ← handoff]; exact lt) (by omega)
  · show ReportInStall inc'.agreed (entries inc'.log) (r1Pos row')
    rw [agreed, log, hy]
    exact (h.report (four f)).append_quiet quiet
  · obtain ⟨adv0, on0⟩ := advisedKept run adv on
    obtain ⟨k, t, st, hr, rep⟩ := h.advised (four f) (by rw [← una, ← smax, ← handoff]; exact run)
      adv0 on0
    have hk := sameR1Stall_lt st
    rw [agreed, log, hy]
    exact ⟨k, t, sameR1Stall_append_quiet _ _ _ _ _ quiet st,
      by rw [List.take_append_of_le_length (Nat.le_of_lt hk)]; exact hr,
      by rw [List.getElem?_append_left hk]; exact rep⟩

/-- The R1 facts for a row that keeps the parts they read, against the same log. -/
theorem R1Row.of_same {row row' : conn.Conn Bf Rn} {inc : Inc Msg} (h : R1Row row inc)
    (four : HasFourTuple row'.state → HasFourTuple row.state := by exact id)
    (iss : row'.send.iss = row.send.iss := by rr_keep)
    (una : row'.send.una = row.send.una := by rr_keep)
    (smax : row'.send.max = row.send.max := by rr_keep)
    (next : row'.send.next = row.send.next := by rr_keep)
    (fin : row'.send.fin = row.send.fin := by rr_keep)
    (flight : row'.flight = row.flight := by rr_keep)
    (recover : row'.congestion.recover = row.congestion.recover := by rr_keep)
    (recovery : row'.congestion.recovery = row.congestion.recovery := by rr_keep)
    (handoff : row'.retrans.first_handoff = row.retrans.first_handoff := by rr_keep)
    (advised : row'.retrans.r1_advised = row.retrans.r1_advised := by rr_keep)
    (settings : row'.settings.reports = row.settings.reports := by rr_keep)
    (window : row'.send.window = row.send.window := by rr_keep)
    (probeSince : row'.retrans.probe_since = row.retrans.probe_since := by rr_keep)
    (answered : TcpEffect.resendAnswered row' = TcpEffect.resendAnswered row := by rr_keep)
    (count : row'.retrans.retransmissions = row.retrans.retransmissions := by rr_keep) :
    R1Row row' inc :=
  h.append_quiet (es := []) four iss una smax
    (fun may => may.of_le una next fin (flight ▸ .refl _)) recover recovery handoff rfl
    (by simp) (by simp) (fun _ a s => ⟨by rw [← advised]; exact a, by rw [← settings]; exact s⟩)
    (fun c => c.of_same four iss una smax handoff window probeSince answered fun _ => count)

/-- A row without a four-tuple has no R1 facts to keep. -/
theorem R1Row.of_not_four {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : ¬ HasFourTuple row.state) : R1Row row inc :=
  ⟨fun f => absurd f h, fun f => absurd f h, fun f => absurd f h, fun f => absurd f h,
    fun f => absurd f h⟩

#print axioms R1Row.append_quiet
#print axioms retransmissionTimeouts_append_le
#print axioms AdviceSince.append_nosend
#print axioms AdviceSince.snoc_sent
#print axioms sameR1Stall_append_quiet
#print axioms ReportInStall.append

end TcpLayerTopRowRecovery
