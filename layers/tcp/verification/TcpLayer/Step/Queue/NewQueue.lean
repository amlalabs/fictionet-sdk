import Pool
import FictionetLayerTcp
import RfcRefines
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.SackRecovery
import RttProofs
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Queue.ChooseLenQueue

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueue

open TcpLayerArrive (bind_ok_inv ok_inj add_ok sub_ok)
open TcpLayerAcceptable (ok_of_spec)

set_option hygiene false in
macro "finq" : tactic => `(tactic| (have e := (Prod.mk.inj (ok_inj h)).1; subst e; exact hq))
section host
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst)

theorem write_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_reset mem s out = ok (s', out')) : HostOk lw s' := by
  unfold Tcp.write_reset at h
  obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have e := (Prod.mk.inj (ok_inj h)).1
  subst e
  exact take_owed_queue lw s s1 o hq h1

theorem write_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64) (out out' : Slice U8)
    (hq : HostOk lw s) (h : Tcp.write_chosen mem s now out = ok (s', out')) : HostOk lw s' := by
  unfold Tcp.write_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · finq
  · obtain ⟨⟨s1, o1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).1
    subst e
    exact write_reset_queue lw s0 s1 out o1 hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> finq

theorem unsent_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.unsent_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.unsent_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    rw [← ok_inj h]
    exact take_owed_queue lw s0 s1 o hq h1
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem deferred_chosen_queue (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hq : HostOk lw s) (h : Tcp.deferred_chosen mem s now = ok s') : HostOk lw s' := by
  unfold Tcp.deferred_chosen at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  split at h
  · fins
  · simp only [lift, bind_ok] at h; fins
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h <;> fins

theorem choose_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) o s'
    (hq : HostOk lw s) (h : Tcp.choose mem s now = ok (o, s')) : HostOk lw s' := by
  unfold Tcp.choose at h
  obtain ⟨⟨o1, s1⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have q1 := choose_len_queue lw s now o1 s1 hq h1
  cases o1 with
  | none =>
    have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
  | some len =>
    cases hp : s1.prepared with
    | Nothing =>
      rw [hp] at h; have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
    | Reset =>
      rw [hp] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
    | Row at' =>
      rw [hp] at h
      obtain ⟨o2, _, h⟩ := bind_ok_inv h
      cases o2 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1
      | some _ => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact q1

theorem tick_row_for_take_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (now : U64) b s'
    (hq : HostOk lw s) (h : Tcp.tick_row_for_take mem s at' now = ok (b, s')) : HostOk lw s' := by
  unfold Tcp.tick_row_for_take at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨t, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨⟨self1, _⟩, h1, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq1 : HostOk lw self1 := by
    split at h1
    · obtain ⟨⟨_, self2⟩, hset, h1⟩ := bind_ok_inv h1
      simp only [uncurry] at h1
      have e := (Prod.mk.inj (ok_inj h1)).1; subst e
      exact settle_listen_queue lw _ _ _ _ hset hq
    · have e := (Prod.mk.inj (ok_inj h1)).1; subst e; exact hq
  obtain ⟨self2, h2, h⟩ := bind_ok_inv h
  have hq2 : HostOk lw self2 := by
    split at h2 <;> (rw [← ok_inj h2]; exact hq1)
  apply ite_ok h <;> (intro h; rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq2)

theorem take_general_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_general mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_general at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  obtain ⟨r, _, h⟩ := bind_ok_inv h
  cases r with
  | Err _ => finp
  | Ok decoded =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; finp
    · intro h
      obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨o, _, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        apply ite_ok h
        · intro h; finp
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s1, h1, h⟩ := bind_ok_inv h
          rw [← (Prod.mk.inj (ok_inj h)).2]
          exact owe_with_ts_queue lw _ s1 _ _ _ _ _ _ _ h1 hq
      | some at' =>
        obtain ⟨⟨b_exp, s1⟩, htick, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have hq1 := tick_row_for_take_queue lw _ at' _ _ s1 hq htick
        have hq := hq1
        apply ite_ok h
        · intro h
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨s2, h2, h⟩ := bind_ok_inv h
              rw [← (Prod.mk.inj (ok_inj h)).2]
              exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq1
          | some _ =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok h
              · intro h; finp
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                apply ite_ok h
                · intro h; finp
                · intro h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
                  have hq3 : HostOk lw s3 := by
                    split at hs3
                    · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                      simp only [uncurry] at hs3
                      rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                    · rw [← ok_inj hs3]; exact hq1
                  obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
                  have hq4 : HostOk lw s4 := by
                    split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
                  obtain ⟨b2, _, h⟩ := bind_ok_inv h
                  cases b2 with
                  | true =>
                    simp only [↓reduceIte] at h
                    rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at h
                    obtain ⟨_, _, h⟩ := bind_ok_inv h
                    obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                    rw [← (Prod.mk.inj (ok_inj h)).2]
                    exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
              have hq3 : HostOk lw s3 := by
                split at hs3
                · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                  simp only [uncurry] at hs3
                  rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                · rw [← ok_inj hs3]; exact hq1
              obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
              have hq4 : HostOk lw s4 := by
                split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
              obtain ⟨b2, _, h⟩ := bind_ok_inv h
              cases b2 with
              | true =>
                simp only [↓reduceIte] at h
                rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                rw [← (Prod.mk.inj (ok_inj h)).2]
                exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; finp
            · intro h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              apply ite_ok h
              · intro h; finp
              · intro h
                obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
                have hq3 : HostOk lw s3 := by
                  split at hs3
                  · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                    simp only [uncurry] at hs3
                    rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
                  · rw [← ok_inj hs3]; exact hq1
                obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
                have hq4 : HostOk lw s4 := by
                  split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
                obtain ⟨b2, _, h⟩ := bind_ok_inv h
                cases b2 with
                | true =>
                  simp only [↓reduceIte] at h
                  rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨s2, h2, h⟩ := bind_ok_inv h
                  rw [← (Prod.mk.inj (ok_inj h)).2]
                  exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4
          · intro h
            obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨⟨_, _, _, _, _, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
            have hq3 : HostOk lw s3 := by
              split at hs3
              · obtain ⟨⟨_, s4⟩, hset, hs3⟩ := bind_ok_inv hs3
                simp only [uncurry] at hs3
                rw [← ok_inj hs3]; exact settle_listen_queue lw _ _ _ _ hset hq1
              · rw [← ok_inj hs3]; exact hq1
            obtain ⟨s4, hs4, h⟩ := bind_ok_inv h
            have hq4 : HostOk lw s4 := by
              split at hs4 <;> (rw [← ok_inj hs4]; exact hq3)
            obtain ⟨b2, _, h⟩ := bind_ok_inv h
            cases b2 with
            | true =>
              simp only [↓reduceIte] at h
              rw [← (Prod.mk.inj (ok_inj h)).2]; exact hq4
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨s2, h2, h⟩ := bind_ok_inv h
              rw [← (Prod.mk.inj (ok_inj h)).2]
              exact owe_with_ts_queue lw _ s2 _ _ _ _ _ _ _ h2 hq4

theorem take_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take mem s n bytes syns now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  have hqr : ∀ t, HostOk lw { s0 with rows := t } := fun _ => hq
  apply ite_ok h
  · intro h
    iterate 24 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    apply ite_ok h
    · intro h
      obtain ⟨o, _, h⟩ := bind_ok_inv h
      cases o with
      | none => exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
      | some at' =>
        obtain ⟨⟨o1, bk⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        cases o1 with
        | none => exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
        | some row =>
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            apply ite_ok h
            · intro h
              iterate 12 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
              apply ite_ok h
              · intro h
                iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                apply ite_ok h
                · intro h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  apply ite_ok h
                  · intro h; finp
                  · intro h
                    iterate 10 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                    apply ite_ok h
                    · intro h; finp
                    · intro h
                      obtain ⟨_, _, h⟩ := bind_ok_inv h
                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                      simp only [uncurry] at h
                      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                      simp only [uncurry] at h
                      apply ite_ok h <;> (intro h; finp)
                · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
              · intro h
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                apply ite_ok h
                · intro h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  apply ite_ok h
                  · intro h; finp
                  · intro h
                    iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨⟨_, _, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨_, _, h⟩ := bind_ok_inv h
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                    simp only [uncurry] at h
                    apply ite_ok h <;> (intro h; finp)
                · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
            · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
          · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ (hqr _) h
    · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h

theorem take_with_ce_queue (s : Tcp M Bf Rn Rw Ow) (n : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (ce : Bool) (now : U64) a s'
    (hq : HostOk lw s) (h : Tcp.take_with_ce mem s n bytes syns ce now = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.take_with_ce at h
  apply ite_ok h
  · intro h; exact take_general_queue lw _ _ _ _ _ _ _ _ hq h
  · intro h; exact take_queue lw _ _ _ _ _ _ _ hq h

theorem report_queue (s s' : Tcp M Bf Rn Rw Ow)
    (e : fictionet_interface_datagrams.Errored (Slice U8))
    (hq : HostOk lw s) (h : Tcp.report mem s e = ok s') : HostOk lw s' := by
  unfold Tcp.report at h
  apply ite_ok h
  · intro h; fins
  · intro h
    obtain ⟨bs, _, h⟩ := bind_ok_inv h
    apply ite_ok h
    · intro h; fins
    · intro h
      obtain ⟨quoted, _, h⟩ := bind_ok_inv h
      apply ite_ok h
      · intro h; fins
      · intro h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨o, _, h⟩ := bind_ok_inv h
        cases o with
        | none => fins
        | some p =>
          obtain ⟨src, dst⟩ := p
          obtain ⟨o1, _, h⟩ := bind_ok_inv h
          cases o1 with
          | none => fins
          | some network =>
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            apply ite_ok h
            · intro h; fins
            · intro h
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              -- the octets and shifts of the quoted ports and sequence number
              iterate 26 obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨o2, _, h⟩ := bind_ok_inv h
              cases o2 with
              | none => fins
              | some at' =>
                obtain ⟨_, _, h⟩ := bind_ok_inv h
                obtain ⟨⟨o3, bk⟩, _, h⟩ := bind_ok_inv h
                simp only [uncurry] at h
                cases o3 with
                | none => fins
                | some row =>
                  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨_, _, h⟩ := bind_ok_inv h
                  obtain ⟨⟨returned, listen⟩, _, h⟩ := bind_ok_inv h
                  simp only [uncurry] at h
                  obtain ⟨next, hnext, h⟩ := bind_ok_inv h
                  have nextQueue : HostOk lw next := by
                    split at hnext
                    · obtain ⟨⟨_, placed⟩, settle, hnext⟩ := bind_ok_inv hnext
                      simp only [uncurry] at hnext
                      rw [← ok_inj hnext]
                      exact settle_listen_queue lw _ _ _ _ settle hq
                    · rw [← ok_inj hnext]
                      exact hq
                  split at h <;> rw [← ok_inj h] <;> exact nextQueue

/-- The trait's `arrive` keeps the queue. -/
theorem arrive_queue (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (b : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) a s'
    (hq : HostOk lw s)
    (h : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem s now b = ok (a, s')) : HostOk lw s' := by
  unfold Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive at h
  split at h
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have e := (Prod.mk.inj (ok_inj h)).2; subst e
        exact step_clock_queue lw _ _ _ _ hq hsc
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        apply ite_ok h
        · intro h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          apply ite_ok h
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_with_ce_queue lw _ _ _ _ _ _ _ _ hq h1
          · intro h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e := (Prod.mk.inj (ok_inj h)).2
            subst e
            exact take_queue lw _ _ _ _ _ _ _ hq h1
        · intro h
          obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have e := (Prod.mk.inj (ok_inj h)).2
          subst e
          exact step_clock_queue lw _ _ _ _ hq hsc
    · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw _ s0 _ _ hq hsc
      obtain ⟨s1, h1, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2
      subst e
      exact report_queue lw _ _ _ hq h1
  all_goals
    obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have e := (Prod.mk.inj (ok_inj h)).2; subst e
    exact step_clock_queue lw _ _ _ _ hq hsc

theorem call_queue (s : Tcp M Bf Rn Rw Ow) (now : U64) (nm : Name)
    (c : fictionet_interface_streams.Call SendParams) x s'
    (hq : HostOk lw s) (h : Tcp.call mem s now nm c = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.call at h
  obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have hq := step_clock_queue lw s s0 _ _ hq hsc
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · finp
  · split at h
    · finp
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h <;> finp

theorem flush_row_reset_queue (s s' : Tcp M Bf Rn Rw Ow) (at' : Usize)
    (hq : HostOk lw s) (h : Tcp.flush_row_reset mem s at' = ok s') : HostOk lw s' := by
  unfold Tcp.flush_row_reset at h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  split at h
  · fins
  · split at h
    · fins
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      exact owe_with_ts_queue lw _ s' _ _ _ _ _ _ _ h hq

theorem connect_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (ends : conn.Ends) (now : U64) x s'
    (hq : HostOk lw s) (h : Tcp.connect mem s at' ends now = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.connect at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · finp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · finp
    · obtain ⟨⟨_, s0⟩, hsc, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have hq := step_clock_queue lw s s0 _ _ hq hsc
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · finp
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h <;> finp

theorem listen_queue (s : Tcp M Bf Rn Rw Ow) (at' : Usize) (port : U16) (bound : conn.Bound) x s'
    (hq : HostOk lw s) (h : Tcp.listen mem s at' port bound = ok (x, s')) : HostOk lw s' := by
  unfold Tcp.listen at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · finp
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · finp
    · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      split at h
      · finp
      · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h <;> finp

theorem new_queue (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s : Tcp M Bf Rn Rw Ow)
    (h : Tcp.new mem config arenas key = ok (some s)) : HostOk lw s := by
  unfold Tcp.new at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · exact absurd (ok_inj h) (by simp)
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · exact absurd (ok_inj h) (by simp)
    · rw [lw.as_ref, bind_ok] at h
      simp only at h
      split at h
      · exact absurd (ok_inj h) (by simp)
      · rename_i hcond
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          have e := Option.some.inj (ok_inj h)
          subst e
          have hpos : (lw.view arenas.owed).length ≠ 0 := by
            intro z
            apply hcond
            have hz : Slice.len (lw.view arenas.owed) = 0#usize := by
              apply UScalar.eq_of_val_eq
              rw [Slice.len_val, z]
              simp
            simp [hz]
          have h0 : (0#usize).val = 0 := by simp
          show (0#usize).val < (lw.view arenas.owed).length ∧
            (0#usize).val ≤ (lw.view arenas.owed).length
          exact ⟨by omega, by omega⟩
        · exact absurd (ok_inj h) (by simp)

end host
end TcpLayerQueue
