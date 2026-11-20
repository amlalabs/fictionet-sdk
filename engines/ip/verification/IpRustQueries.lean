import IpRustValid
import IpRustCharge
import IpRustLinks

/-! # Step theorems for the queries

`sourceFor` (RFC 1122 3.3.4.2 (3) and 3.4, GET_SRCADDR): the translated
`source_for4` and `source_for6` queue the address `source` picks, and the spec
queues any address `SourceChoice` allows. Both are stated in the `UpperStep`
shape: taken, the spec admits the same message to a related state; not
taken, the engine is as it was and the spec admits no step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Queries

variable {B : Type} (bytes : B → List U8)

theorem min_len_eq {T : Type} (l : config.List T) (n : Usize) (hv : n.val = min l.len.val 8) :
    listed l = l.items.val.take n.val := by
  rw [listed_eq, hv]

/-! ## The source address -/

theorem loopback6_val : config.LOOPBACK6.val = 1 := by
  unfold config.LOOPBACK6; rfl

/-- The IPv4 source `first_local4` picks is one `SourceChoice` allows: the
first host address, which the valid configuration makes assignable; none
when the host has no IPv4 address, and then no address is assignable. -/
theorem first_local4_spec (c : config.Config) (Q S F H : Usize)
    (valid : (conf c Q S F H).Valid) :
    ∃ o, engine.Config.first_local4 c = ok o ∧
      IpSpec.SourceChoice (conf c Q S F H) false (o.map a4) := by
  obtain ⟨n, hn, hnv⟩ := count_spec config.Local4.Insts.CoreMarkerCopy c.local4
  have hl := min_len_eq c.local4 n hnv
  unfold engine.Config.first_local4
  rw [hn, bind_ok]
  by_cases zero : n = 0#usize
  · simp only [zero, ↓reduceIte]
    refine ⟨none, rfl, fun a ok => ?_⟩
    have local4 := ok.2.1
    have e : listed c.local4 = [] := by rw [hl, zero]; simp
    simp [conf, e] at local4
  · have pos : 0 < n.val := by
      have : n.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (by simpa using h))
      omega
    simp only [zero, ↓reduceIte]
    obtain ⟨l, hx, hxv⟩ := index_ok c.local4.items 0#usize (by simp)
    rw [hx, bind_ok]
    refine ⟨some l.address, rfl, ?_⟩
    have mem : l ∈ listed c.local4 := by
      rw [hl]
      have : (c.local4.items.val.take n.val)[0]? = some l := by
        rw [List.getElem?_take]; simp only [pos, ↓reduceIte]; simpa using hxv
      exact List.mem_of_getElem? this
    have loc : (conf c Q S F H).local4 (a4 l.address) = true := by
      simp only [conf, List.any_eq_true, beq_iff_eq]
      exact ⟨l, mem, rfl⟩
    obtain ⟨len, b0, b127, b224, bc⟩ := valid.local4 _ loc
    simp only [Option.map, IpSpec.SourceChoice, IpSpec.Assignable, Bool.false_eq_true,
      ↓reduceIte]
    refine ⟨len, loc, ?_, ?_⟩
    · have notLimited : IpSpec.limited4 (a4 l.address) = false := by
        unfold IpSpec.limited4
        by_contra h
        have e : a4 l.address = [255, 255, 255, 255] := by simpa using h
        rw [e] at b224
        simp [FictionetSpec.Ip.byteAt] at b224
      simp only [IpSpec.validSource4, notLimited, bc, IpSpec.multicast4, IpSpec.loopback4,
        IpSpec.classE4, Bool.not_false, Bool.true_and, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, ne_eq]
      omega
    · simp only [IpSpec.thisNetwork4, beq_eq_false_iff_ne]
      exact b0

/-- The scan of `first_assignable6` from position `i`: the first listed own
address that is not loopback, or none when every one from `i` is loopback. -/
theorem first_assignable6_loop_spec (l : config.List U128) (n : Usize) (hn : n.val ≤ 8) :
    ∀ k (i : Usize), n.val - i.val = k →
      ∃ o, engine.first_assignable6_loop l n i = ok o ∧
        match o with
        | some a => a ∈ l.items.val.take n.val ∧ a.val ≠ 1
        | none => ∀ j, i.val ≤ j → j < n.val → ∀ a, l.items.val[j]? = some a → a.val = 1 := by
  intro k
  induction k with
  | zero =>
    intro i hk
    rw [engine.first_assignable6_loop]
    have : ¬ i < n := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [this, ↓reduceIte]
    exact ⟨none, rfl, fun j hj hj' => by omega⟩
  | succ k ih =>
    intro i hk
    rw [engine.first_assignable6_loop]
    have lt : i < n := (UScalar.lt_equiv _ _).mpr (by omega)
    simp only [lt, ↓reduceIte]
    obtain ⟨a, ha, hav⟩ := index_ok l.items i (by have := (UScalar.lt_equiv _ _).mp lt; simp; omega)
    rw [ha, bind_ok]
    have iv : i.val < n.val := (UScalar.lt_equiv _ _).mp lt
    by_cases one : a.val = 1
    · have same : (a != config.LOOPBACK6) = false := by
        simp only [bne_eq_false_iff_eq]; exact UScalar.eq_of_val_eq (by rw [one, loopback6_val])
      simp only [same, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hi1, bind_ok]
      obtain ⟨o, ho, out⟩ := ih i1 (by simp at hi1v; omega)
      refine ⟨o, ho, ?_⟩
      cases o with
      | some x => exact out
      | none =>
        intro j hj hj' x hx
        by_cases e : j = i.val
        · subst e; rw [hav] at hx; cases hx; exact one
        · exact out j (by simp at hi1v; omega) hj' x hx
    · have differ : (a != config.LOOPBACK6) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; apply one; rw [h, loopback6_val]
      simp only [differ, ↓reduceIte]
      refine ⟨some a, rfl, ?_, one⟩
      have : (l.items.val.take n.val)[i.val]? = some a := by
        rw [List.getElem?_take]; simp only [iv, ↓reduceIte]; exact hav
      exact List.mem_of_getElem? this

/-- The IPv6 source `first_assignable6` picks is one `SourceChoice` allows. -/
theorem first_assignable6_spec (c : config.Config) (Q S F H : Usize)
    (valid : (conf c Q S F H).Valid) :
    ∃ o, engine.first_assignable6 c = ok o ∧
      IpSpec.SourceChoice (conf c Q S F H) true (o.map a16) := by
  obtain ⟨n, hn, hnv⟩ := count_spec core.marker.CopyU128 c.own6
  have hl := min_len_eq c.own6 n hnv
  unfold engine.first_assignable6
  rw [hn, bind_ok]
  obtain ⟨o, ho, out⟩ := first_assignable6_loop_spec c.own6 n (by omega) _ 0#usize rfl
  refine ⟨o, ho, ?_⟩
  cases o with
  | some a =>
    obtain ⟨mem, notOne⟩ := out
    have own : (conf c Q S F H).own6 (a16 a) = true := by
      simp only [conf, List.any_eq_true, beq_iff_eq]
      exact ⟨a, by rw [hl]; exact mem, rfl⟩
    obtain ⟨len, b255, nz⟩ := valid.own6 _ own
    simp only [Option.map, IpSpec.SourceChoice, IpSpec.Assignable, ↓reduceIte]
    refine ⟨len, own, ?_, ?_, nz⟩
    · simp only [IpSpec.multicast6, beq_eq_false_iff_ne]; exact b255
    · simp only [IpSpec.loopback6, beq_eq_false_iff_ne]
      exact fun h => notOne (a16_loopback.mp h)
  | none =>
    intro x ok
    simp only [IpSpec.Assignable, ↓reduceIte] at ok
    obtain ⟨-, own, -, notLoop, -⟩ := ok
    simp only [conf, List.any_eq_true, beq_iff_eq] at own
    obtain ⟨a, mem, rfl⟩ := own
    rw [hl] at mem
    obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem mem
    have jn : j < n.val := by simp at hj; omega
    have one := out j (by simp) jn a (by
      rw [List.getElem_take] at hjv; rw [List.getElem?_eq_getElem (by simp at hj ⊢; omega), hjv])
    have : IpSpec.loopback6 (a16 a) = true := by
      simp only [IpSpec.loopback6, beq_iff_eq]; exact a16_loopback.mpr one
    rw [this] at notLoop
    cases notLoop

/-- `source`: the address the engine picks for `remote` is one the spec's
`SourceChoice` allows for `remote`'s family. -/
theorem source_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (valid : (conf s.config Q S F H).Valid) (remote : fictionet_core.net.header.Address)
    (tos : U8) :
    ∃ o, engine.Ip.source inst s remote tos = ok o ∧
      IpSpec.SourceChoice (conf s.config Q S F H) (isV6 remote) (optAddr o) := by
  unfold engine.Ip.source
  cases remote with
  | V4 _ =>
    obtain ⟨o, ho, out⟩ := first_local4_spec s.config Q S F H valid
    rw [ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl, out⟩
    | some a => exact ⟨some (.V4 a), rfl, out⟩
  | V6 _ =>
    obtain ⟨o, ho, out⟩ := first_assignable6_spec s.config Q S F H valid
    rw [ho, bind_ok]
    cases o with
    | none => exact ⟨none, rfl, out⟩
    | some a => exact ⟨some (.V6 a), rfl, out⟩

/-- Two choices `SourceChoice` allows have the same charge: an assignable
address has its family's length, and none is allowed only when no address is. -/
theorem source_choice_storage {cfg : IpSpec.Config} {v : Bool} {o o' : Option (List UInt8)}
    (h : IpSpec.SourceChoice cfg v o) (h' : IpSpec.SourceChoice cfg v o') :
    IpSpec.storageAddress o' = IpSpec.storageAddress o := by
  have len : ∀ a, IpSpec.Assignable cfg v a → a.length = if v then 16 else 4 := by
    intro a ok
    unfold IpSpec.Assignable at ok
    cases v <;> simp only [Bool.false_eq_true, ↓reduceIte] at ok ⊢ <;> exact ok.1
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some a' => exact absurd h' (h a')
  | some a =>
    cases o' with
    | none => exact absurd h (h' a)
    | some a' =>
      simp only [IpSpec.storageAddress, Option.getD_some]
      rw [len a h, len a' h']

theorem fits_emit_same {cfg : IpSpec.Config} {m : IpSpec.Machine} {o o' : IpSpec.Output}
    (h : (m.emit o).Fits cfg) (e : o'.storage = o.storage) : (m.emit o').Fits cfg := by
  have s1 := storage_emit m o
  have s2 := storage_emit m o'
  unfold IpSpec.Machine.Fits at h ⊢
  simp only [IpSpec.Machine.emit, List.length_append, List.length_singleton] at h s1 s2 ⊢
  omega

/-- No `sourceFor` step is admitted when the engine's choice does not fit:
every choice the spec allows has the same charge. -/
theorem sourceFor_none {cfg : IpSpec.Config} {m : IpSpec.Machine} {r : List UInt8} {t : Nat}
    {v : Bool} {o : Option (List UInt8)} (choice : IpSpec.SourceChoice cfg v o)
    (full : ¬ (m.emit (.source o)).Fits cfg) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.sourceFor r t v) m' := by
  rintro ⟨m', h⟩
  cases h with
  | accept t room =>
    cases t with
    | sourceFor _ _ _ o' ok' =>
      exact full (fits_emit_same room (by
        simp only [IpSpec.Output.storage]; exact source_choice_storage ok' choice))
  | congested lower => exact (lower : False)

/-- GET_SRCADDR, two-sided (`UpperStep`): the engine queues its choice of
source for `remote`, which `SourceChoice` allows, exactly when the spec admits
`sourceFor`; otherwise nothing changes and no step is admitted. -/
theorem source_choice_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (remote : fictionet_core.net.header.Address)
    (tos : U8) :
    ∃ r s', (do let choice ← engine.Ip.source inst s remote tos
                engine.Ip.emit inst s (engine.Output.Source choice)) = ok (r, s') ∧
      UpperStep bytes s m (.sourceFor (addr remote) tos.val (isV6 remote)) r s' := by
  obtain ⟨o, ho, choice⟩ := source_spec inst s rel.valid remote tos
  obtain ⟨c, hc, hcv⟩ := spec_storage_addr o
  have charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst (.Source o) = ok c := by
    simp [engine.output_storage, hc]
  have small : c.val < 2 ^ 32 := by
    rw [hcv]
    cases o with
    | none => simp [optAddr, IpSpec.storageAddress]
    | some a => cases a <;> simp [optAddr, addr, IpSpec.storageAddress, length_a4, length_a16]
  obtain ⟨r, s', run, cfg, kept, out⟩ := emit_spec bytes inst s m rel (.Source o) c charge
    (by simp only [output, IpSpec.Output.storage]; exact hcv) (by omega) trivial trivial
  refine ⟨r, s', by rw [ho, bind_ok]; exact run, cfg, kept, ?_⟩
  by_cases taken : r = true
  · rw [ite_yes taken] at out ⊢
    obtain ⟨fit, rel'⟩ := out
    exact ⟨_, .accept (.sourceFor m _ _ _ _ choice) fit, rel'⟩
  · rw [ite_no taken] at out ⊢
    exact ⟨out.1, sourceFor_none choice out.2⟩

/-- `source_for4`: GET_SRCADDR for an IPv4 remote, two-sided. -/
theorem source_for4_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (remote : U32)
    (tos : U8) :
    ∃ r s', engine.Ip.source_for4 inst s remote tos = ok (r, s') ∧
      UpperStep bytes s m (.sourceFor (a4 remote) tos.val false) r s' := by
  obtain ⟨r, s', run, step⟩ := source_choice_refines bytes inst s m rel (.V4 remote) tos
  exact ⟨r, s', by unfold engine.Ip.source_for4; exact run, step⟩

/-- `source_for6`: GET_SRCADDR for an IPv6 remote, two-sided. -/
theorem source_for6_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (remote : U128)
    (tos : U8) :
    ∃ r s', engine.Ip.source_for6 inst s remote tos = ok (r, s') ∧
      UpperStep bytes s m (.sourceFor (a16 remote) tos.val true) r s' := by
  obtain ⟨r, s', run, step⟩ := source_choice_refines bytes inst s m rel (.V6 remote) tos
  exact ⟨r, s', by unfold engine.Ip.source_for6; exact run, step⟩

end Queries

end IpRust
