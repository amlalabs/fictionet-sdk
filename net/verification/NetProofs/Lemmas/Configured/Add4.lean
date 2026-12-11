import NetProofs.Lemmas.Configured.Defs
import IpLayer.Effect.Host.Add4
import IpLayer.Effect.Build
import LinkLayer.Inv.State.Memory
import Library

/-! # `Host::add4` on the stack's IP host

On the stack's arrays `Host::add4` either refuses and leaves the host as it
was (a full table, or an address a host may not hold beside the ones it
holds: the place it tried is put back), or takes the address into the next
place. What it does reads only the address table, its length and the
address limit (`stack_add4`). So the addresses `Stack::configure` took one
by one (`Took`) are the addresses `Ip::build` adds, each taken (`TookAll`),
on any host with the same table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The stack's IPv4 address table as a mutable slice. -/
theorem mut4_eq (R MB : Usize) (a : Std.Array Cidr4 4#usize) :
    (StackEffect.stackMem R MB).coreconvertAsMutSelf_Addresses4SliceCidr4Inst.as_mut a =
      ok (a.to_slice, LinkLayerState.arrayMutBack a) := rfl

/-- Writing a table's own slice back leaves it as it was. -/
theorem back_self {α : Type} {n : Usize} (a : Std.Array α n) :
    LinkLayerState.arrayMutBack a a.to_slice = a := by
  apply Std.Array.ext
  simp [Std.Array.val_to_slice, a.property]

/-- Setting place `n` and keeping the first `n + 1` places keeps the first `n`
and the new value. -/
theorem take_set_succ {α : Type} (l : List α) (n : Nat) (x : α) (hn : n < l.length) :
    (l.set n x).take (n + 1) = l.take n ++ [x] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_set, List.length_append, List.length_singleton]
    omega
  · intro k hk1 hk2
    simp only [List.length_take, List.length_set] at hk1
    rw [List.getElem_take, List.getElem_set]
    by_cases hkeq : n = k
    · subst hkeq
      simp only [↓reduceIte]
      rw [List.getElem_append_right (by simp only [List.length_take]; omega)]
      simp [show n - min n l.length = 0 by omega]
    · have hklt' : k < n := by omega
      simp only [hkeq, ↓reduceIte]
      rw [List.getElem_append_left (by simp only [List.length_take]; omega), List.getElem_take]

/-- What `Host::add4` does on the stack's IP host. It changes only the
address table and its length; it does the same on any host with the same
table, length and limit; refusing, it changes nothing; taking, it appends
the address to the addresses held, which pass `Ip::addrs_valid`. -/
theorem stack_add4 {R MB : Usize} {h h1 : StackHost R MB} {c : Cidr4} {b : Bool}
    (run : Host.add4 (StackEffect.stackMem R MB) h c = ok (b, h1)) :
    h1 = { h with v4 := h1.v4, v4_len := h1.v4_len } ∧
    (∀ k : StackHost R MB, k.v4 = h.v4 → k.v4_len = h.v4_len → k.address_limits = h.address_limits →
      Host.add4 (StackEffect.stackMem R MB) k c = ok (b, { k with v4 := h1.v4, v4_len := h1.v4_len })) ∧
    (b = false → h1 = h) ∧
    (b = true → h1.v4_len.val = h.v4_len.val + 1 ∧
      h1.v4.val.take h1.v4_len.val = h.v4.val.take h.v4_len.val ++ [c] ∧
      ∃ s : Slice Cidr4, s.val = h1.v4.val.take h1.v4_len.val ∧
        Ip.addrs_valid (StackEffect.stackMem R MB) s (Array.to_slice (Std.Array.empty Cidr6)) = ok true) := by
  rw [IpEffect.add4_eq, mut4_eq R MB, bind_ok] at run
  change (if (decide (h.v4_len >= Slice.len h.v4.to_slice) ||
      decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _ at run
  by_cases full : ((h.v4_len >= Slice.len h.v4.to_slice) || (h.v4_len >= h.address_limits.fst)) = true
  · simp only [full, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_, fun _ => by rw [back_self], fun hb => Bool.noConfusion hb⟩
    intro k hk4 hkl hkm
    rw [IpEffect.add4_eq, mut4_eq R MB, bind_ok, hk4, hkl, hkm]
    change (if (decide (h.v4_len >= Slice.len h.v4.to_slice) ||
        decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _
    simp only [full, ↓reduceIte]
  · have arenaRoom : ¬ (h.v4_len >= Slice.len h.v4.to_slice) := by
      intro noRoom
      exact full (by simp [noRoom])
    have hlt : h.v4_len.val < h.v4.to_slice.length := by scalar_tac
    simp only [full, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨kept, hkept, hkeptv⟩ := ok_of_spec (Slice.index_usize_spec h.v4.to_slice h.v4_len hlt)
    obtain ⟨s4', hupd, hs4'⟩ := ok_of_spec (Slice.update_spec h.v4.to_slice h.v4_len c hlt)
    have hadd_spec : h.v4_len + 1#usize ⦃ i1 => i1.val = h.v4_len.val + 1 ⦄ := by
      step as ⟨i1, hi1⟩
      omega
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
    have hl4 : s4'.val.length = (4#usize).val := by
      rw [hs4']
      simp [Std.Array.val_to_slice, h.v4.property]
    have hlen' : s4'.length = h.v4.to_slice.length := by
      simp only [Slice.length, hl4, Std.Array.val_to_slice, h.v4.property]
    obtain ⟨held, hheld, hheldv, -⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := i1 } s4'
        (by show i1.val ≤ s4'.length; omega))
    have hheld' : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Cidr4)
        s4' { «end» := i1 } = ok held := hheld
    rw [hkept, bind_ok, hupd, bind_ok, hi1, bind_ok, hheld', bind_ok] at run
    obtain ⟨valid, hvalid, run⟩ := Library.bind_ok_inv run
    have hset : s4'.val = h.v4.val.set h.v4_len.val c := by
      rw [hs4']
      simp [Std.Array.val_to_slice]
    cases valid with
    | true =>
      simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨rfl, ?_, fun hb => Bool.noConfusion hb, fun _ => ⟨hi1v, ?_, held, ?_, hvalid⟩⟩
      · intro k hk4 hkl hkm
        rw [IpEffect.add4_eq, mut4_eq R MB, bind_ok, hk4, hkl, hkm]
        change (if (decide (h.v4_len >= Slice.len h.v4.to_slice) ||
            decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _
        simp only [full, Bool.false_eq_true, ↓reduceIte]
        rw [hkept, bind_ok, hupd, bind_ok, hi1, bind_ok, hheld', bind_ok, hvalid, bind_ok]
        simp only [↓reduceIte]
      · show (LinkLayerState.arrayMutBack h.v4 s4').val.take i1.val = _
        rw [LinkLayerState.arrayMutBack_val _ _ hl4, hi1v, hset]
        exact take_set_succ _ _ _ (by rw [h.v4.property]; simpa [Slice.length, Std.Array.val_to_slice,
          h.v4.property] using hlt)
      · show held.val = (LinkLayerState.arrayMutBack h.v4 s4').val.take i1.val
        rw [LinkLayerState.arrayMutBack_val _ _ hl4, hheldv]
        simp [List.slice]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      have hlt' : h.v4_len.val < s4'.length := by omega
      obtain ⟨s4'', hupd', hs4''⟩ := ok_of_spec (Slice.update_spec s4' h.v4_len kept hlt')
      rw [hupd', bind_ok] at run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      have hback : s4'' = h.v4.to_slice := by
        apply Slice.ext
        rw [hs4'', hs4']
        simp [hkeptv]
      refine ⟨rfl, ?_, fun _ => by rw [hback, back_self], fun hb => Bool.noConfusion hb⟩
      intro k hk4 hkl hkm
      rw [IpEffect.add4_eq, mut4_eq R MB, bind_ok, hk4, hkl, hkm]
      change (if (decide (h.v4_len >= Slice.len h.v4.to_slice) ||
          decide (h.v4_len >= h.address_limits.fst)) = true then _ else _) = _
      simp only [full, Bool.false_eq_true, ↓reduceIte]
      rw [hkept, bind_ok, hupd, bind_ok, hi1, bind_ok, hheld', bind_ok, hvalid, bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hupd', bind_ok]

/-- `Host::add4` takes every address of `cs` in turn, from `h` to `h'`. -/
inductive TookAll {R MB : Usize} : StackHost R MB → List Cidr4 → StackHost R MB → Prop
  | nil {h : StackHost R MB} : TookAll h [] h
  | cons {h h1 h' : StackHost R MB} {c : Cidr4} {cs : List Cidr4}
      (add : Host.add4 (StackEffect.stackMem R MB) h c = ok (true, h1)) (rest : TookAll h1 cs h') :
      TookAll h (c :: cs) h'

/-- The addresses `Host::add4` took, one by one, from where it started. -/
theorem Took.tookAll {R MB : Usize} {h h' : StackHost R MB} {cs taken : List Cidr4} (took : Took h cs h' taken) :
    TookAll h taken h' := by
  induction took with
  | nil => exact .nil
  | took add _ ih => exact .cons add ih
  | refused add _ ih =>
    have same := (stack_add4 add).2.2.1 rfl
    rw [same] at ih
    exact ih

/-- Taking addresses changes only the address table and its length. -/
theorem TookAll.frame {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr4} (all : TookAll h cs h') :
    h' = { h with v4 := h'.v4, v4_len := h'.v4_len } := by
  induction all with
  | nil => rfl
  | cons add _ ih =>
    refine ih.trans ?_
    rw [(stack_add4 add).1]

/-- `TookAll.frame`, with the new table and length named. -/
theorem TookAll.frame_exists {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr4} (all : TookAll h cs h') :
    ∃ v n, h' = { h with v4 := v, v4_len := n } :=
  ⟨_, _, all.frame⟩

/-- The same addresses are taken on any host with the same table, length and limit. -/
theorem TookAll.transfer {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr4} (all : TookAll h cs h') :
    ∀ (k : StackHost R MB), k.v4 = h.v4 → k.v4_len = h.v4_len → k.address_limits = h.address_limits →
      TookAll k cs { k with v4 := h'.v4, v4_len := h'.v4_len } := by
  induction all with
  | nil =>
    intro k v4 len _
    rw [← v4, ← len]
    exact .nil
  | cons add _ ih =>
    intro k v4 len lim
    obtain ⟨shape, move, -, -⟩ := stack_add4 add
    refine .cons (move k v4 len lim) ?_
    exact ih _ rfl rfl (lim.trans (congrArg (fun x : StackHost R MB => x.address_limits) shape).symm)

/-- The addresses held after are those held before, then the ones taken. -/
theorem TookAll.held {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr4} (all : TookAll h cs h') :
    h'.v4.val.take h'.v4_len.val = h.v4.val.take h.v4_len.val ++ cs := by
  induction all with
  | nil => simp
  | cons add _ ih =>
    obtain ⟨-, grow, -⟩ := (stack_add4 add).2.2.2 rfl
    rw [ih, grow]
    simp

/-- After the last address taken, the addresses held pass `Ip::addrs_valid`. -/
theorem TookAll.valid {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr4} (all : TookAll h cs h') :
    cs ≠ [] → ∃ s : Slice Cidr4, s.val = h'.v4.val.take h'.v4_len.val ∧
      Ip.addrs_valid (StackEffect.stackMem R MB) s (Array.to_slice (Std.Array.empty Cidr6)) = ok true := by
  induction all with
  | nil => intro some; exact absurd rfl some
  | @cons h h1 h' c cs add rest ih =>
    intro _
    by_cases hcs : cs = []
    · subst hcs
      cases rest
      exact ((stack_add4 add).2.2.2 rfl).2.2
    · exact ih hcs

/-- `Ip::build`'s IPv4 loop over a slice takes, in order, the addresses
taken one by one from the same place on. -/
theorem TookAll.buildRun {R MB : Usize} (ip : StackEffect.StackIp R MB) (s : Slice Cidr4) :
    ∀ (n : Nat) (i : Usize) (h h' : StackHost R MB), s.length - i.val = n → i.val ≤ s.length →
      TookAll h (s.val.drop i.val) h' →
      IpEffect.BuildAdd4Run (StackEffect.stackMem R MB) s { ip with host := h } true i { ip with host := h' } true := by
  intro n
  induction n with
  | zero =>
    intro i h h' hn hi all
    have hend : s.val.drop i.val = [] := List.drop_eq_nil_iff.mpr (by simp only [Slice.length] at hn hi; omega)
    rw [hend] at all
    cases all
    have hge : ¬ (i < Slice.len s) := by scalar_tac
    exact .done (by simp [hge])
  | succ n ih =>
    intro i h h' hn hi all
    have hlt : i.val < s.length := by omega
    have hdrop : s.val.drop i.val = s.val[i.val] :: s.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons (by simpa [Slice.length] using hlt)
    rw [hdrop] at all
    cases all with
    | cons add rest =>
      obtain ⟨c, hc, hcv⟩ := ok_of_spec (Slice.index_usize_spec s i hlt)
      rw [hcv] at hc
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have hi1e : i1.val = i.val + 1 := by
        have one : (1#usize : Usize).val = 1 := rfl
        omega
      refine .step (by scalar_tac) rfl hc add hi1 ?_
      exact ih i1 _ h' (by omega) (by omega) (by rw [hi1e]; exact rest)

end NetConfigured
