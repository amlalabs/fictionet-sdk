import CoreProofs.Lemmas.Loop.Admissible
import FictionetLayerTcp.Groups.Tcp_next_owed_loop
import TcpLayer.Effect.Tcp.FollowsSameHost
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.OwedWithin

/-! # `Tcp::next_owed`, the one place proofs read it

Chooses the first owed reply that does not wait. A reply to the remote address
of an earlier one waits with that one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt ChosenReply)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- Each reply from the chosen one on to the one that `behind` chooses goes to the remote address of an earlier one. -/
structure PassesOver (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (behind : Usize) : Prop where
  ahead : (chosenOwed s).val ≤ (chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow)).val
  inside : (chosenOwed s).val ≤ s.owed_len.val →
    (chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow)).val ≤ s.owed_len.val
  follow : ∀ nth : Usize, (chosenOwed s).val ≤ nth.val →
    nth.val < (chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow)).val →
    Tcp.follows_same_host mem s nth = ok true

theorem PassesOver.refl (s : Tcp M Bf Rn Rw Ow) : PassesOver mem s s.owed_behind :=
  ⟨le_rfl, id, fun _ low high => absurd high (Nat.not_lt.mpr low)⟩

/-- The chosen reply is passed over, and then others. -/
theorem PassesOver.step {s : Tcp M Bf Rn Rw Ow} {behind : Usize} (below : chosenOwed s < s.owed_len)
    (follows : Tcp.follows_same_host mem s (chosenOwed s) = ok true)
    (rest : PassesOver mem { s with owed_behind := chosenOwed s } behind) : PassesOver mem s behind := by
  have set_ : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8 := fun clear =>
    absurd (Tcp.follows_same_host_behind follows) (by rw [chosenOwed_first clear]; exact Nat.lt_irrefl 0)
  have next : (chosenOwed ({ s with owed_behind := chosenOwed s } : Tcp M Bf Rn Rw Ow)).val = (chosenOwed s).val + 1 :=
    chosenOwed_behind set_ (Nat.lt_of_lt_of_le below (by scalar_tac))
  refine ⟨(Nat.le_succ _).trans (next.ge.trans rest.ahead), fun _ => rest.inside (next.trans_le below), fun nth low high => ?_⟩
  rcases Nat.eq_or_lt_of_le low with same | past
  · rwa [← UScalar.eq_of_val_eq same]
  · exact Tcp.follows_same_host_same (a := { s with owed_behind := chosenOwed s }) (b := s) rfl rfl
        (rest.follow nth (next.trans_le past) high)

/-- What `next_owed` answers: the length of the reply it chose, or that every
one waits. Only `owed_behind` and `prepared` are written. -/
inductive NextOwedRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) :
    Option Usize → Tcp M Bf Rn Rw Ow → Prop
  | chosen {behind : Usize} {reply : Owed}
      (below : chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow) < s.owed_len)
      (passed : PassesOver mem s behind)
      (alone : Tcp.follows_same_host mem { s with owed_behind := behind }
        (chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow)) = ok false)
      (read : Tcp.owed_at mem s (chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow)) = ok reply) :
      NextOwedRun mem s (some (wireLen reply))
        { s with owed_behind := behind, prepared := .Reset }
  | wait {behind : Usize}
      (passed : PassesOver mem s behind)
      (all : ¬ chosenOwed ({ s with owed_behind := behind } : Tcp M Bf Rn Rw Ow) < s.owed_len) :
      NextOwedRun mem s none { s with owed_behind := behind, prepared := .Nothing }

/-- The answer and the host's fields, as the loop gives them. -/
private def parts (answer : Option Usize) (s : Tcp M Bf Rn Rw Ow) :=
  (answer, s.rows, s.owed, s.owed_start, s.owed_len, s.owed_behind, s.key, s.cookies,
    s.cookie_sent_at, s.cookie_ack_mtu, s.generation, s.turn, s.prepared, s.built, s.reports_owed,
    s.advice_owed, s.too_big, s.device_mtu, s.micros, s.deferred_mask, s.deferred_at,
    s.text_untimed, s.clock, s.flows, s.sizes)

private theorem loop_run : ∀ (s : Tcp M Bf Rn Rw Ow) r, Tcp.next_owed_loop mem s = ok r →
    ∃ answer s', r = parts answer s' ∧ NextOwedRun mem s answer s' := by
  apply Tcp.next_owed_loop.fixpoint_induct mem
    (motive := fun f => ∀ s r, f s = ok r → ∃ answer s', r = parts answer s' ∧
      NextOwedRun mem s answer s')
  · exact Loop.answers_admissible1 _
  · intro f ih s r run
    dsimp only at run
    rw [Tcp.chosen_owed_eq, bind_ok] at run
    split at run
    · rename_i below
      rw [bind_ok] at run
      obtain ⟨follows, asked, run⟩ := Library.bind_ok_inv run
      split at run
      · rename_i yes
        obtain ⟨answer, s', same, rest⟩ := ih _ _ run
        refine ⟨answer, s', same, ?_⟩
        cases rest with
        | wait passed all => exact .wait (.step below (yes ▸ asked) passed) all
        | chosen next passed alone read => exact .chosen next (.step below (yes ▸ asked) passed) alone read
      · rename_i alone
        obtain ⟨reply, read, run⟩ := Library.bind_ok_inv run
        rw [owed_wire_len_eq, bind_ok] at run
        refine ⟨_, { s with prepared := .Reset }, (Library.ok_inj run).symm,
          .chosen (behind := s.owed_behind) below (.refl s) ?_ ?_⟩
        · rw [asked, Bool.eq_false_iff.mpr alone]
        · exact (Tcp.owed_at_congr mem rfl rfl _).trans read
    · rename_i all
      exact ⟨_, { s with prepared := .Nothing }, (Library.ok_inj run).symm,
        .wait (behind := s.owed_behind) (.refl s) all⟩

/-- Every answer of `next_owed` is one `NextOwedRun` says. -/
theorem Tcp.next_owed_run {s s' : Tcp M Bf Rn Rw Ow} {answer : Option Usize}
    (run : fictionet_layer_tcp.Tcp.next_owed mem s = ok (answer, s')) :
    NextOwedRun mem s answer s' := by
  obtain ⟨r, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, rfl, means⟩ := loop_run _ _ loop
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact means

private theorem loop_rows (table : Rw) : ∀ (s : Tcp M Bf Rn Rw Ow) r, Tcp.next_owed_loop mem s = ok r →
    Tcp.next_owed_loop mem { s with rows := table } = ok (r.1, table, r.2.2) := by
  apply Tcp.next_owed_loop.fixpoint_induct mem
    (motive := fun f => ∀ s r, f s = ok r →
      Tcp.next_owed_loop mem { s with rows := table } = ok (r.1, table, r.2.2))
  · exact Loop.answers_admissible1 _
  · intro f ih s r run
    have same : chosenOwed ({ s with rows := table } : Tcp M Bf Rn Rw Ow) = chosenOwed s := chosenOwed_congr rfl rfl
    rw [Tcp.next_owed_loop, Tcp.chosen_owed_eq, bind_ok, same]
    dsimp only at run ⊢
    rw [Tcp.chosen_owed_eq, bind_ok] at run
    split at run
    · rename_i below
      rw [bind_ok] at run
      obtain ⟨follows, asked, run⟩ := Library.bind_ok_inv run
      rw [ite_eq_left below, bind_ok, Tcp.follows_same_host_same (a := s)
        (b := { s with rows := table }) rfl rfl asked, bind_ok]
      split at run
      · rename_i wait; rw [ite_eq_left wait]; exact ih _ _ run
      · rename_i alone
        obtain ⟨reply, read, run⟩ := Library.bind_ok_inv run
        obtain ⟨len, wire, run⟩ := Library.bind_ok_inv run
        rw [ite_eq_right alone, (Tcp.owed_at_congr mem
          (a := { s with rows := table, prepared := .Reset }) rfl rfl _).trans read, bind_ok, wire,
          bind_ok]
        obtain rfl := Library.ok_inj run
        rfl
    · rename_i none_
      rw [ite_eq_right none_]
      obtain rfl := Library.ok_inj run
      rfl

/-- It neither reads nor writes the rows. -/
theorem Tcp.next_owed_rows {s s' : Tcp M Bf Rn Rw Ow} {answer : Option Usize} (table : Rw)
    (run : fictionet_layer_tcp.Tcp.next_owed mem s = ok (answer, s')) :
    fictionet_layer_tcp.Tcp.next_owed mem { s with rows := table } =
      ok (answer, { s' with rows := table }) := by
  obtain ⟨r, loop, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  rw [fictionet_layer_tcp.Tcp.next_owed, loop_rows table _ _ loop, bind_ok]
  rfl

variable {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s s' : Tcp M Bf Rn Rw Ow}

/-- The reply it chose is the first that was not deferred, and none before it
goes to its address. -/
theorem NextOwedRun.reply {len : Usize} (ring : OwedRing lw s)
    (run : NextOwedRun mem s (some len) s') :
    ∃ reply, ChosenReply lw s' reply ∧ len = wireLen reply := by
  cases run with
  | @chosen behind reply below _ alone read =>
    have here := Tcp.owedAt_of_owed_at ring below read
    refine ⟨reply, ⟨below, here, fun earlier lt other at_ same => ?_⟩, rfl⟩
    obtain ⟨_, asked, means⟩ := Tcp.follows_same_host_spec
      (s := { s with owed_behind := behind }) ⟨ring.start_lt, ring.len_le⟩ below here
    obtain rfl := Library.ok_inj (alone.symm.trans asked)
    exact Bool.false_ne_true (means.mpr ⟨earlier, lt, other, at_, same⟩)

/-- While every reply waits it chooses none. -/
theorem Tcp.next_owed_waiting (wait : ¬ chosenOwed s < s.owed_len) :
    fictionet_layer_tcp.Tcp.next_owed mem s = ok (none, { s with prepared := .Nothing }) := by
  rw [fictionet_layer_tcp.Tcp.next_owed, Tcp.next_owed_loop, Tcp.chosen_owed_eq, bind_ok,
    ite_eq_right wait, bind_ok]
  rfl

/-- While none was deferred the first reply is chosen. -/
theorem Tcp.next_owed_first (ring : OwedRing lw s) (some_ : 0 < s.owed_len.val)
    (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8) {reply : Owed}
    (read : owedAt lw s 0 = some reply) :
    fictionet_layer_tcp.Tcp.next_owed mem s =
      ok (some (wireLen reply), { s with prepared := .Reset }) := by
  obtain ⟨_, at_, same⟩ := Tcp.owed_at_spec (nth := 0#usize) ring some_
  obtain rfl := Option.some.inj (same.symm.trans read)
  rw [fictionet_layer_tcp.Tcp.next_owed, Tcp.next_owed_loop, Tcp.chosen_owed_eq, bind_ok,
    chosenOwed_first clear, ite_eq_left (show (0#usize) < s.owed_len from some_), bind_ok,
    Tcp.follows_same_host_first ring some_, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte,
    Tcp.owed_at_congr mem (a := { s with prepared := .Reset }) (b := s) rfl rfl, at_, bind_ok,
    owed_wire_len_eq]
  rfl

/-- It answers for every queue that lies in its storage. -/
theorem Tcp.next_owed_total (ring : OwedRing lw s) :
    ∃ answer s', fictionet_layer_tcp.Tcp.next_owed mem s = ok (answer, s') := by
  suffices loop : ∃ r, Tcp.next_owed_loop mem s = ok r by
    obtain ⟨r, loop⟩ := loop
    exact ⟨_, _, by rw [fictionet_layer_tcp.Tcp.next_owed, loop, bind_ok]; rfl⟩
  generalize left : s.owed_len.val - (chosenOwed s).val = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    rw [Tcp.next_owed_loop, Tcp.chosen_owed_eq, bind_ok]
    split
    · rename_i below
      obtain ⟨reply, at_, here⟩ := Tcp.owed_at_spec ring below
      obtain ⟨found, asked, means⟩ := Tcp.follows_same_host_spec ring below here
      rw [bind_ok, asked, bind_ok]
      cases found with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte,
          Tcp.owed_at_congr mem (a := { s with prepared := .Reset }) (b := s) rfl rfl, at_, bind_ok,
          owed_wire_len_eq]
        exact ⟨_, rfl⟩
      | true =>
        obtain ⟨_, earlier, -⟩ := means.mp rfl
        have set_ : s.deferred_mask &&& DEFERRED_OWED ≠ 0#u8 := fun clear => by
          rw [chosenOwed_first clear] at earlier; exact absurd earlier (by simp)
        have next := chosenOwed_behind
          (s := ({ s with owed_behind := chosenOwed s } : Tcp M Bf Rn Rw Ow)) set_
          (Nat.lt_of_lt_of_le below (by scalar_tac))
        simp only [↓reduceIte]
        have : (chosenOwed s).val < s.owed_len.val := below
        exact ih _ (by dsimp only at next ⊢; omega) ⟨ring.start_lt, ring.len_le⟩ rfl
    · exact ⟨_, rfl⟩

end TcpEffect
