import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Recovery.Retx

/-! # Positions resent in a loss episode lie below SND.NXT

`episodeRetransmitted a tr y` says a send of the open loss episode retransmitted position `y`,
a 32-bit sequence number. This module places such a position as an offset from the ISS: along a
correct log (`seqState`, `TcpProtoSpec.SendStream`) SND.UNA and SND.NXT sit at offsets `U` and
`X` from the ISS, the episode's `recover` at an offset `X0` with `U ≤ X0 ≤ X` (an ACK that
brings SND.UNA to `recover` ends the episode), and every position the episode resent at an
offset `k < X` no more than a window below `X0`. So a position at or past SND.NXT, within half
the sequence space of SND.UNA, was not resent in the episode (`not_resent_past_nxt`): a segment
of new data resends nothing.
-/

open TcpProtoSpec TcpProtoSpec.SendStream
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopRowEmitRxtHigh

variable {a : Agreed} {net : Network} {cfg : LocalConfig}

/-- The offset of SND.NXT from the ISS after the log. -/
def nxtOff (a : Agreed) (tr : List (Entry Msg)) : Nat :=
  1 + sentNew a tr + (ourFinSeq (proj tr)).isSome.toNat

/-- Every position resent in the open episode, as an offset from the ISS. -/
def Placed (a : Agreed) (tr : List (Entry Msg)) : Prop :=
  ∀ e, (lossEpisode a tr).1 = some e →
    ∃ s U X0, (sndState a (proj tr)).iss = some s ∧
      HasIss (fun _ _ => True) a (proj tr) s (sentNew a tr) U ∧
      e.recover = s + UInt32.ofNat X0 ∧ U ≤ X0 ∧ X0 ≤ nxtOff a tr ∧
      ∀ y, episodeRetransmitted a tr y = true →
        ∃ k, y = s + UInt32.ofNat k ∧ k < nxtOff a tr ∧ X0 ≤ k + 1073807362

theorem hasIss_bounds {V : Nat → UInt8 → Prop} {p : List Event} {s : UInt32} {N U : Nat}
    (hi : HasIss V a p s N U) :
    U ≤ 1 + N + (ourFinSeq p).isSome.toNat ∧
      1 + N + (ourFinSeq p).isSome.toNat ≤ U + 1073807361 := by
  have h1 := hi.uLe
  have h2 := hi.span
  have h3 : (ourFinSeq p).isSome.toNat ≤ 1 := Bool.toNat_le _
  have e1 : (2 : Nat) ^ 30 = 1073741824 := by norm_num
  have e2 : (2 : Nat) ^ 16 = 65536 := by norm_num
  omega

/-- Two offsets less than a cycle apart that name one sequence number are equal. -/
theorem off_eq {s : UInt32} {U U' : Nat} (h : s + UInt32.ofNat U = s + UInt32.ofNat U')
    (h1 : U ≤ U' + 4294967295) (h2 : U' ≤ U + 4294967295) : U = U' := by
  rcases Nat.le_total U U' with le | le
  · exact pos_inj s h le (by norm_num; omega)
  · exact (pos_inj s h.symm le (by norm_num; omega)).symm

/-- The offsets the log's send variables sit at, once the ISS is chosen. -/
theorem hasIss_of_valid (tr : List (Entry Msg)) (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) {s : UInt32}
    (hiss : (sndState a (proj tr)).iss = some s) :
    ∃ U, HasIss (fun _ _ => True) a (proj tr) s (sentNew a tr) U := by
  rcases seqState (net := net) (cfg := cfg) (a := a) (fun _ _ => True) tr shape events
      (fun pe _ => by split <;> intros <;> trivial) with ⟨none, -, -⟩ | ⟨s', U, hs', hi⟩
  · rw [none] at hiss; cases hiss
  · rw [hs'] at hiss
    obtain rfl := Option.some.inj hiss
    exact ⟨U, hi⟩

theorem proj_snoc_sent (l : List (Entry Msg)) (x : Tx) (m : SendMore) :
    proj (l ++ [.sent x m]) = proj l ++ [.sent x] := by
  simp [proj, List.filterMap_append, Entry.event?]

theorem proj_snoc_received (l : List (Entry Msg)) (x : Rx) (m : RecvMore) :
    proj (l ++ [.received x m]) = proj l ++ [.received x] := by
  simp [proj, List.filterMap_append, Entry.event?]

/-- A send keeps SND.UNA once the ISS is chosen. -/
theorem sndStep_sent_una (st : SndState) (p : List Event) (x : Tx) {s : UInt32}
    (hiss : st.iss = some s) : (sndStep a st (p, .sent x)).una = st.una := by
  unfold sndStep
  dsimp only
  split
  · rfl
  · rw [hiss]

/-- A receipt keeps SND.UNA or moves it forward, to at most SND.NXT. -/
theorem sndStep_rx_una (st : SndState) (p : List Event) (r : Rx) :
    (sndStep a st (p, .received r)).una = st.una ∨
      (lt32 st.una (sndStep a st (p, .received r)).una = true ∧
        le32 (sndStep a st (p, .received r)).una st.nxt = true) := by
  unfold sndStep
  dsimp only
  split
  · by_cases hadv : (lt32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true
    · right
      simp only [hadv, ↓reduceIte]
      exact Bool.and_eq_true_iff.mp hadv
    · left
      simp only [hadv, Bool.false_eq_true, ↓reduceIte]
  · split
    · exact Or.inl rfl
    · exact Or.inl rfl

/-- An event that is neither a send nor a receipt keeps the send variables. -/
theorem sndState_other (p : List Event) (e : Event) (he1 : e.tx? = none) (he2 : e.rx? = none) :
    sndState a (p ++ [e]) = sndState a p := by
  rw [ZeroWindow.sndState_append]
  unfold sndStep
  cases e <;> simp_all [Event.tx?, Event.rx?]

/-! ## The loss episode across one entry -/

theorem lossEpisode_snoc_sent (l : List (Entry Msg)) (x : Tx) (m : SendMore) :
    (lossEpisode a (l ++ [.sent x m])).1 = (lossEpisode a l).1 := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize (prefixes l).foldl _ _ = acc
  rcases acc with ⟨_ | e, _ | w⟩ <;> dsimp only
  split
  · split <;> rfl
  · rfl

theorem lossEpisode_snoc_received (l : List (Entry Msg)) (x : Rx) (m : RecvMore) (e : LossEpisode)
    (h : (lossEpisode a (l ++ [.received x m])).1 = some e) :
    (lossEpisode a l).1 = some e ∧
      (le32 e.recover (sndState a (proj (l ++ [.received x m]))).una &&
        acksNew a (proj l) x) = false := by
  unfold lossEpisode at h ⊢
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append] at h
  simp only [List.foldl_cons, List.foldl_nil] at h
  generalize (prefixes l).foldl _ _ = acc at h ⊢
  rcases acc with ⟨_ | e0, _ | w⟩ <;> dsimp only at h
  · cases h
  · split at h <;> cases h
  · split at h
    · rename_i c
      split at h <;> cases h
    · rename_i c
      obtain rfl := Option.some.inj h
      exact ⟨rfl, by simpa using c⟩
  · split at h
    · rename_i c
      split at h <;> cases h
    · rename_i c
      obtain rfl := Option.some.inj h
      exact ⟨rfl, by simpa using c⟩

theorem lossEpisode_snoc_loss (l : List (Entry Msg)) (t : Nat) (y0 : UInt32) :
    (lossEpisode a (l ++ [.lossDetected t y0])).1 =
      match (lossEpisode a l).1 with
      | some e => some e
      | none => some { recover := (sndState a (proj l)).nxt,
                       segments := outstandingSegments a l,
                       flight := if (sndState a (proj l)).iss.isSome then
                         ((sndState a (proj l)).nxt - (sndState a (proj l)).una).toNat else 0 } := by
  unfold lossEpisode
  rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize (prefixes l).foldl _ _ = acc
  rcases acc with ⟨_ | e, w⟩ <;> rfl

/-! ## The steps -/

/-- An entry that is no send and keeps the episode, the send variables and our FIN. -/
theorem Placed.carry {l : List (Entry Msg)} {en : Entry Msg} (hJ : Placed a l)
    (hle : (lossEpisode a (l ++ [en])).1 = (lossEpisode a l).1)
    (hns : ∀ x m, en ≠ .sent x m)
    (hsnd : sndState a (proj (l ++ [en])) = sndState a (proj l))
    (hfin : ourFinSeq (proj (l ++ [en])) = ourFinSeq (proj l))
    (hI : ∀ s, (sndState a (proj (l ++ [en]))).iss = some s →
      ∃ U, HasIss (fun _ _ => True) a (proj (l ++ [en])) s (sentNew a (l ++ [en])) U) :
    Placed a (l ++ [en]) := by
  intro e he
  rw [hle] at he
  obtain ⟨s, U, X0, hiss, hi, hrec, h1, h2, h3⟩ := hJ e he
  have hiss' : (sndState a (proj (l ++ [en]))).iss = some s := by rw [hsnd]; exact hiss
  obtain ⟨U', hi'⟩ := hI s hiss'
  have hN : sentNew a (l ++ [en]) = sentNew a l := by
    rw [sentNew_snoc]
    cases en <;> first | rfl | exact absurd rfl (hns _ _)
  have hX : nxtOff a (l ++ [en]) = nxtOff a l := by unfold nxtOff; rw [hN, hfin]
  have b := hasIss_bounds hi
  have b' := hasIss_bounds hi'
  rw [hN, hfin] at b'
  have hU : U' = U := by
    apply off_eq (s := s)
    · rw [← hi'.una, ← hi.una, hsnd]
    · omega
    · omega
  subst hU
  refine ⟨s, U', X0, hiss', hi', hrec, h1, by rw [hX]; exact h2, fun y hy => ?_⟩
  rw [hX]
  exact h3 y (TcpLayerTopRowRecovery.episodeRetransmitted_snoc_nosent hns hy).2

/-- **Every position resent in the open episode sits at an offset below SND.NXT's**, along a
correct log. -/
theorem placed : ∀ tr : List (Entry Msg), ShapeOk tr →
    (∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) → LossDetectedOk a tr → Placed a tr := by
  refine snoc_induct ?_ ?_
  · intro _ _ _ e he
    simp [lossEpisode, prefixes, prefixesAux] at he
  · intro l en ih shape events loss
    have shapeL : ShapeOk l := fun e he => shape e (List.mem_append_left _ he)
    have lossL : LossDetectedOk a l := fun pe hm => loss pe (mem_prefixes_snoc hm)
    have hI : ∀ s, (sndState a (proj (l ++ [en]))).iss = some s →
        ∃ U, HasIss (fun _ _ => True) a (proj (l ++ [en])) s (sentNew a (l ++ [en])) U :=
      fun s hs => hasIss_of_valid (net := net) (cfg := cfg) _ shape events hs
    -- the entry adds no event, or one event
    have same_of_none : Entry.event? en = none → proj (l ++ [en]) = proj l := by
      intro h
      simp [proj, List.filterMap_append, h]
    have eventsOf : ∀ ev, Entry.event? en = some ev →
        proj (l ++ [en]) = proj l ++ [ev] ∧ (∀ pe ∈ withPrefix (proj l), EventOk net cfg a pe) ∧
          EventOk net cfg a (proj l, ev) := by
      intro ev h
      have hp : proj (l ++ [en]) = proj l ++ [ev] := by
        simp [proj, List.filterMap_append, h]
      rw [hp] at events
      exact ⟨hp, (allOk_snoc events).1, (allOk_snoc events).2⟩
    have eventsL : ∀ pe ∈ withPrefix (proj l), EventOk net cfg a pe := by
      cases h : Entry.event? en with
      | none => rw [same_of_none h] at events; exact events
      | some ev => exact (eventsOf ev h).2.1
    have hJ := ih shapeL eventsL lossL
    -- an entry whose event, if any, is neither a send nor a receipt
    have other : (∀ x m, en ≠ .sent x m) →
        (∀ ev, Entry.event? en = some ev → ev.tx? = none ∧ ev.rx? = none) →
        (lossEpisode a (l ++ [en])).1 = (lossEpisode a l).1 → Placed a (l ++ [en]) := by
      intro hns hev hle
      cases h : Entry.event? en with
      | none =>
        exact hJ.carry hle hns (by rw [same_of_none h]) (by rw [same_of_none h]) hI
      | some ev =>
        obtain ⟨hp, -, -⟩ := eventsOf ev h
        obtain ⟨t1, t2⟩ := hev ev h
        exact hJ.carry hle hns (by rw [hp]; exact sndState_other _ _ t1 t2)
          (by rw [hp]; exact ourFinSeq_notSent _ _ t1) hI
    have keepEp : ∀ en' : Entry Msg, (∀ x m, en' ≠ .sent x m) → (∀ x m, en' ≠ .received x m) →
        (∀ t y, en' ≠ .lossDetected t y) → (∀ t, en' ≠ .timerExpired t) →
        (lossEpisode a (l ++ [en'])).1 = (lossEpisode a l).1 := by
      intro en' h1 h2 h3 h4
      unfold lossEpisode
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.foldl_append]
      cases en' <;> first
        | rfl
        | exact absurd rfl (h1 _ _)
        | exact absurd rfl (h2 _ _)
        | exact absurd rfl (h3 _ _)
        | exact absurd rfl (h4 _)
    cases en with
    | sent x m =>
      intro e he
      rw [lossEpisode_snoc_sent] at he
      obtain ⟨s, U, X0, hiss, hi, hrec, h1, h2, h3⟩ := hJ e he
      obtain ⟨hp, -, evOk⟩ := eventsOf (.sent x) rfl
      have sendOk : SendOk net cfg a (proj l) x := evOk.2.2.2.2.2.2
      have dlen := data_le sendOk
      have hiss' : (sndState a (proj (l ++ [.sent x m]))).iss = some s := by
        rw [hp]; exact iss_stays _ _ hiss
      obtain ⟨U', hi'⟩ := hI s hiss'
      have hN : sentNew a (l ++ [.sent x m]) = sentNew a l + newOctets a (proj l) x.seg :=
        sentNew_snoc a l _
      have hnew : newOctets a (proj l) x.seg ≤ x.seg.data.length := by
        unfold newOctets
        split
        · exact (List.length_filter_le _ _).trans (by simp)
        · exact Nat.zero_le _
      have hfin : (ourFinSeq (proj l)).isSome.toNat ≤
          (ourFinSeq (proj (l ++ [.sent x m]))).isSome.toNat := by
        rw [hp, ourFinSeq_append]
        cases ourFinSeq (proj l) with
        | some f => exact Nat.le_refl _
        | none => exact Nat.zero_le _
      have hfin1 : (ourFinSeq (proj (l ++ [.sent x m]))).isSome.toNat ≤ 1 := Bool.toNat_le _
      have b := hasIss_bounds hi
      have b' := hasIss_bounds hi'
      have huna : (sndState a (proj (l ++ [.sent x m]))).una = (sndState a (proj l)).una := by
        rw [hp, ZeroWindow.sndState_append]
        exact sndStep_sent_una _ _ _ hiss
      have hU : U' = U := by
        apply off_eq (s := s)
        · rw [← hi'.una, ← hi.una, huna]
        · omega
        · omega
      subst hU
      have hXle : nxtOff a l ≤ nxtOff a (l ++ [.sent x m]) := by unfold nxtOff; omega
      refine ⟨s, U', X0, hiss', hi', hrec, h1, Nat.le_trans h2 hXle, fun y hy => ?_⟩
      rw [TcpLayerTopRowRecovery.episodeRetransmitted_snoc, he] at hy
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hy
      rcases hy with old | new
      · obtain ⟨k, hk, hlt, hge⟩ := h3 y old
        exact ⟨k, hk, Nat.lt_of_lt_of_le hlt hXle, hge⟩
      · -- outstanding when it went: between SND.UNA and SND.NXT
        unfold retransmits outstanding at new
        simp only [Bool.and_eq_true] at new
        have hin := new.2.2
        rw [inRange32_toNat, decide_eq_true_eq, hi.una, hi.nxt, sub_pos] at hin
        have hy' : y = s + UInt32.ofNat (U' + (y - (s + UInt32.ofNat U')).toNat) := by
          rw [← pos_add, ← pos_of]
        refine ⟨U' + (y - (s + UInt32.ofNat U')).toNat, hy', ?_, ?_⟩
        · unfold nxtOff at hXle ⊢
          norm_num at hin
          omega
        · unfold nxtOff at h2
          omega
    | received x m =>
      intro e he
      obtain ⟨heOld, hcond⟩ := lossEpisode_snoc_received l x m e he
      obtain ⟨s, U, X0, hiss, hi, hrec, h1, h2, h3⟩ := hJ e heOld
      have hp := proj_snoc_received l x m
      have hiss' : (sndState a (proj (l ++ [.received x m]))).iss = some s := by
        rw [hp]; exact iss_stays _ _ hiss
      obtain ⟨U', hi'⟩ := hI s hiss'
      have hN : sentNew a (l ++ [.received x m]) = sentNew a l := by
        rw [sentNew_snoc]; rfl
      have hfin : ourFinSeq (proj (l ++ [.received x m])) = ourFinSeq (proj l) := by
        rw [hp]; exact ourFinSeq_notSent _ _ rfl
      have hX : nxtOff a (l ++ [.received x m]) = nxtOff a l := by unfold nxtOff; rw [hN, hfin]
      have b := hasIss_bounds hi
      have b' := hasIss_bounds hi'
      rw [hN, hfin] at b'
      have hunaEq : (sndState a (proj (l ++ [.received x m]))).una =
          (sndStep a (sndState a (proj l)) (proj l, .received x)).una := by
        rw [hp, ZeroWindow.sndState_append]
      have hUs : U ≤ U' ∧ U' ≤ X0 := by
        rcases sndStep_rx_una (a := a) (sndState a (proj l)) (proj l) x with same | ⟨adv, -⟩
        · have hU : U' = U := by
            apply off_eq (s := s)
            · rw [← hi'.una, ← hi.una, hunaEq, same]
            · omega
            · omega
          omega
        · rw [← hunaEq] at adv
          have newAck : acksNew a (proj l) x = true := by
            unfold acksNew
            rw [← hp]; exact adv
          rw [newAck, Bool.and_true, hrec, hi'.una] at hcond
          rw [hi.una, hi'.una, lt32_toNat, sub_pos] at adv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at adv
          have hlt : U < U' := by
            norm_num at adv
            omega
          refine ⟨Nat.le_of_lt hlt, ?_⟩
          by_contra hgt
          have hle : X0 ≤ U' := by omega
          rw [le32_pos s hle (by unfold nxtOff at h2; norm_num; omega)] at hcond
          cases hcond
      refine ⟨s, U', X0, hiss', hi', hrec, hUs.2, by rw [hX]; exact h2, fun y hy => ?_⟩
      rw [hX]
      exact h3 y (TcpLayerTopRowRecovery.episodeRetransmitted_snoc_nosent
        (fun _ _ h => by cases h) hy).2
    | lossDetected t y0 =>
      cases hold : (lossEpisode a l).1 with
      | some e0 =>
        exact other (fun _ _ h => by cases h) (fun ev h => by cases h)
          (by rw [lossEpisode_snoc_loss, hold])
      | none =>
        intro e he
        rw [lossEpisode_snoc_loss, hold] at he
        obtain rfl := Option.some.inj he
        have hp : proj (l ++ [.lossDetected t y0]) = proj l := same_of_none rfl
        -- the loss is of an outstanding position: the ISS is chosen
        have hout := (loss (l, .lossDetected t y0)
          (EndpointSatisfiable.mem_prefixes_last l _)).1
        dsimp only at hout
        unfold outstanding at hout
        simp only [Bool.and_eq_true] at hout
        obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hout.1
        have hiss' : (sndState a (proj (l ++ [.lossDetected t y0]))).iss = some s := by
          rw [hp]; exact hs
        obtain ⟨U', hi'⟩ := hI s hiss'
        have b' := hasIss_bounds hi'
        refine ⟨s, U', nxtOff a (l ++ [.lossDetected t y0]), hiss', hi', ?_,
          (by unfold nxtOff; exact b'.1), Nat.le_refl _,
          fun y hy => ?_⟩
        · show (sndState a (proj l)).nxt = _
          rw [← hp, hi'.nxt]
          rfl
        · rw [TcpLayerTopRowRecovery.episodeRetransmitted_snoc, hold] at hy
          simp at hy
    | timerExpired t =>
      intro e he
      rw [TcpLayerTopRowRecovery.lossEpisode_fst_snoc_timer] at he
      cases he
    | wire ev =>
      have notTx : ev.tx? = none := by
        have := shape (.wire ev) (by simp)
        cases ev <;> first | rfl | exact this.elim
      have notRx : ev.rx? = none := by
        have := shape (.wire ev) (by simp)
        cases ev <;> first | rfl | exact this.elim
      exact other (fun _ _ h => by cases h)
        (fun ev' h => by
          obtain rfl : ev = ev' := Option.some.inj h
          exact ⟨notTx, notRx⟩)
        (keepEp _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h))
    | user t c =>
      exact other (fun _ _ h => by cases h)
        (fun ev h => by
          cases c <;> first
            | (cases h; done)
            | (cases h; exact ⟨rfl, rfl⟩))
        (keepEp _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h))
    | _ =>
      exact other (fun _ _ h => by cases h) (fun ev h => by cases h)
        (keepEp _ (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
          (fun _ h => by cases h))

/-- **A position at or past SND.NXT was not resent in the open episode.** `una` and `nxt` are
whole-number positions of SND.UNA and SND.NXT (any lift of the 32-bit values), and `z` a
position from `nxt` on, within half the sequence space of `una`. -/
theorem not_resent_past_nxt {tr : List (Entry Msg)} (shape : ShapeOk tr)
    (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe) (loss : LossDetectedOk a tr)
    (hep : (lossEpisode a tr).1.isSome = true) {una nxt z : Nat}
    (huna : (sndState a (proj tr)).una = UInt32.ofNat una)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat nxt)
    (hle : una ≤ nxt)
    (hz1 : nxt ≤ z) (hz2 : z < una + 2147483648) :
    episodeRetransmitted a tr (UInt32.ofNat z) = false := by
  cases hy : episodeRetransmitted a tr (UInt32.ofNat z) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hep
    obtain ⟨s, U, X0, -, hi, -, h1, h2, h3⟩ := placed (net := net) (cfg := cfg) tr shape events loss e he
    obtain ⟨k, hk, hlt, hge⟩ := h3 _ hy
    have b := hasIss_bounds hi
    unfold nxtOff at hlt h2
    -- SND.NXT - SND.UNA and the position - SND.UNA, read both ways
    have f1 : ((s + UInt32.ofNat (1 + sentNew a tr + (ourFinSeq (proj tr)).isSome.toNat)) -
        (s + UInt32.ofNat U)).toNat = (UInt32.ofNat nxt - UInt32.ofNat una).toNat := by
      rw [← hi.nxt, ← hi.una, hnxt, huna]
    have f2 : ((s + UInt32.ofNat k) - (s + UInt32.ofNat U)).toNat =
        (UInt32.ofNat z - UInt32.ofNat una).toNat := by
      rw [← hk, ← hi.una, huna]
    rw [sub_pos, UInt32.toNat_sub] at f1 f2
    simp only [UInt32.toNat_ofNat'] at f1 f2
    norm_num at f1 f2
    omega

#print axioms placed
#print axioms not_resent_past_nxt

end TcpLayerTopRowEmitRxtHigh
