import NetProofs.Lemmas.Configured.Add4
import IpLayer.Effect.Host.Add6
import IpLayer.Lemmas.Host.HostJoinGroup6

/-! # `Host::add6` on the stack's IP host

As for `Host::add4` (`Configured/Add4.lean`): on the stack's arrays
`Host::add6` refuses and leaves the host as it was, or takes a valid address
into the next place, reading only the IPv6 table, its length and the limit. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace NetConfigured

private theorem ok_of_spec {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- The test `Ip::addrs_valid` makes of one IPv6 address (RFC 4291 sections
2.5 and 2.7): prefix at most 128, not multicast, not `::`, not `::1`. -/
def Valid6 (e : Cidr6) : Prop :=
  e.«prefix».val ≤ 128 ∧ e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1

/-- What `Host::add6` does on the stack's IP host. -/
theorem stack_add6 {R MB : Usize} {h h1 : StackHost R MB} {c : Cidr6} {b : Bool}
    (run : Host.add6 (StackEffect.stackMem R MB) h c = ok (b, h1)) :
    h1 = { h with v6 := h1.v6, v6_len := h1.v6_len } ∧
    (∀ k : StackHost R MB, k.v6 = h.v6 → k.v6_len = h.v6_len → k.address_limits = h.address_limits →
      Host.add6 (StackEffect.stackMem R MB) k c = ok (b, { k with v6 := h1.v6, v6_len := h1.v6_len })) ∧
    (b = false → h1 = h) ∧
    (b = true → h1.v6_len.val = h.v6_len.val + 1 ∧
      h1.v6.val.take h1.v6_len.val = h.v6.val.take h.v6_len.val ++ [c] ∧ Valid6 c) := by
  rw [IpEffect.add6_eq] at run
  obtain ⟨valid, hvalid, run⟩ := Library.bind_ok_inv run
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run
    refine ⟨rfl, ?_, fun _ => rfl, fun hb => Bool.noConfusion hb⟩
    intro k hk6 hkl _
    rw [IpEffect.add6_eq, hvalid, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← hk6, ← hkl]
  | true =>
    have hc : Valid6 c := by
      obtain ⟨v, hv, post⟩ := ok_of_spec (IpLayerHost.addrs_valid_spec (StackEffect.stackMem R MB)
        (Array.to_slice (Std.Array.empty Cidr4)) (Array.to_slice (Std.Array.make 1#usize [c])))
      rw [hvalid, ok.injEq] at hv
      exact (post hv.symm).2 c (by simp [Std.Array.val_to_slice])
    simp only [↓reduceIte] at run
    rw [LinkLayerState.array_as_mut_eq, bind_ok] at run
    change (if (decide (h.v6_len >= Slice.len h.v6.to_slice) ||
        decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _ at run
    by_cases full : ((h.v6_len >= Slice.len h.v6.to_slice) || (h.v6_len >= h.address_limits.snd)) = true
    · simp only [full, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨rfl, ?_, fun _ => by rw [back_self], fun hb => Bool.noConfusion hb⟩
      intro k hk6 hkl hkm
      rw [IpEffect.add6_eq, hvalid, bind_ok]
      simp only [↓reduceIte]
      rw [LinkLayerState.array_as_mut_eq, bind_ok, hk6, hkl, hkm]
      change (if (decide (h.v6_len >= Slice.len h.v6.to_slice) ||
          decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
      simp only [full, ↓reduceIte]
    · have arenaRoom : ¬ (h.v6_len >= Slice.len h.v6.to_slice) := by
        intro noRoom
        exact full (by simp [noRoom])
      have hlt : h.v6_len.val < h.v6.to_slice.length := by scalar_tac
      simp only [full, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨s6', hupd, hs6'⟩ := ok_of_spec (Slice.update_spec h.v6.to_slice h.v6_len c hlt)
      have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
        step as ⟨i1, hi1⟩
        omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
      have hl6 : s6'.val.length = (4#usize).val := by
        rw [hs6']
        simp [Std.Array.val_to_slice, h.v6.property]
      have hset : s6'.val = h.v6.val.set h.v6_len.val c := by
        rw [hs6']
        simp [Std.Array.val_to_slice]
      rw [hupd, bind_ok, hi1, bind_ok, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      refine ⟨rfl, ?_, fun hb => Bool.noConfusion hb, fun _ => ⟨hi1v, ?_, hc⟩⟩
      · intro k hk6 hkl hkm
        rw [IpEffect.add6_eq, hvalid, bind_ok]
        simp only [↓reduceIte]
        rw [LinkLayerState.array_as_mut_eq, bind_ok, hk6, hkl, hkm]
        change (if (decide (h.v6_len >= Slice.len h.v6.to_slice) ||
            decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _
        simp only [full, Bool.false_eq_true, ↓reduceIte]
        rw [hupd, bind_ok, hi1, bind_ok]
      · show (LinkLayerState.arrayMutBack h.v6 s6').val.take i1.val = _
        rw [LinkLayerState.arrayMutBack_val _ _ hl6, hi1v, hset]
        exact take_set_succ _ _ _ (by simpa [Slice.length, Std.Array.val_to_slice] using hlt)

/-- `Host::add6` takes every address of `cs` in turn, from `h` to `h'`. -/
inductive TookAll6 {R MB : Usize} : StackHost R MB → List Cidr6 → StackHost R MB → Prop
  | nil {h : StackHost R MB} : TookAll6 h [] h
  | cons {h h1 h' : StackHost R MB} {c : Cidr6} {cs : List Cidr6}
      (add : Host.add6 (StackEffect.stackMem R MB) h c = ok (true, h1)) (rest : TookAll6 h1 cs h') :
      TookAll6 h (c :: cs) h'

/-- Taking IPv6 addresses changes only the IPv6 table and its length. -/
theorem TookAll6.frame {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr6} (all : TookAll6 h cs h') :
    h' = { h with v6 := h'.v6, v6_len := h'.v6_len } := by
  induction all with
  | nil => rfl
  | cons add _ ih =>
    refine ih.trans ?_
    rw [(stack_add6 add).1]

/-- `TookAll6.frame`, with the new table and length named. -/
theorem TookAll6.frame_exists {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr6} (all : TookAll6 h cs h') :
    ∃ v n, h' = { h with v6 := v, v6_len := n } :=
  ⟨_, _, all.frame⟩

/-- The same IPv6 addresses are taken on any host with the same table,
length and limit. -/
theorem TookAll6.transfer {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr6} (all : TookAll6 h cs h') :
    ∀ (k : StackHost R MB), k.v6 = h.v6 → k.v6_len = h.v6_len → k.address_limits = h.address_limits →
      TookAll6 k cs { k with v6 := h'.v6, v6_len := h'.v6_len } := by
  induction all with
  | nil =>
    intro k v6 len _
    rw [← v6, ← len]
    exact .nil
  | cons add _ ih =>
    intro k v6 len lim
    obtain ⟨shape, move, -, -⟩ := stack_add6 add
    refine .cons (move k v6 len lim) ?_
    exact ih _ rfl rfl (lim.trans (congrArg (fun x : StackHost R MB => x.address_limits) shape).symm)

/-- The IPv6 addresses held after are those held before, then the ones taken. -/
theorem TookAll6.held {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr6} (all : TookAll6 h cs h') :
    h'.v6.val.take h'.v6_len.val = h.v6.val.take h.v6_len.val ++ cs := by
  induction all with
  | nil => simp
  | cons add _ ih =>
    obtain ⟨-, grow, -⟩ := (stack_add6 add).2.2.2 rfl
    rw [ih, grow]
    simp

/-- Every IPv6 address taken is valid. -/
theorem TookAll6.valid {R MB : Usize} {h h' : StackHost R MB} {cs : List Cidr6} (all : TookAll6 h cs h') :
    ∀ e ∈ cs, Valid6 e := by
  induction all with
  | nil => intro e he; simp at he
  | cons add _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | later
    · exact ((stack_add6 add).2.2.2 rfl).2.2
    · exact ih e later

/-- `Ip::build`'s IPv6 loop over a slice takes, in order, the addresses
taken one by one from the same place on. -/
theorem TookAll6.buildRun {R MB : Usize} (ip : StackEffect.StackIp R MB) (s : Slice Cidr6) :
    ∀ (n : Nat) (i : Usize) (h h' : StackHost R MB), s.length - i.val = n → i.val ≤ s.length →
      TookAll6 h (s.val.drop i.val) h' →
      IpEffect.BuildAdd6Run (StackEffect.stackMem R MB) s { ip with host := h } true i { ip with host := h' } true := by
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
