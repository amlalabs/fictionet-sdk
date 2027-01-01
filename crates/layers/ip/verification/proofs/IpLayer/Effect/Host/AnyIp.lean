import IpLayer.Lemmas.Host.IsDirect4Loop
import Library

/-! # `Host::any_ip_ours4` and `Host::any_ip_ours6` (`crates/layers/ip/src/v4.rs`, `v6.rs`)

The one place in the IP layer that opens them: what they answer, from what the calls they
make answer; what an address taken in shows; nothing with `any_ip` off, as in the host
`Ip::build` makes (`IpLayerHost.ConfigOk`); and what they read of the host. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What `any_ip_ours4` answers, from what the calls it makes answer: `any_ip` is on, the address
is unicast, and the gateway of its route is an address the host holds. -/
theorem any_ip_ours4_answers (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U32} {unicast : Bool} {table : Slice routes.Route4}
    {gateway : Option U32} {own : U32 → Bool} (isUnicast : routes.is_unicast4 a = ok unicast)
    (tableRead : mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table)
    (lookedUp : routes.lookup4 table h.routes4_len h.default4 a h.now = ok gateway)
    (holds : ∀ g, gateway = some g → Host.holds4 mem h g = ok (own g)) :
    v4.Host.any_ip_ours4 mem h a = ok (h.config.any_ip && unicast && gateway.any own) := by
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at
  cases h.config.any_ip <;> cases unicast <;> cases gateway <;> simp_all

/-- `Configured6::is_duplicate_loop` checks whether `address` is marked duplicate from `at_` on. -/
private theorem is_duplicate_loop_from (six : Configured6) (address : U128) :
    ∀ (fuel : Nat) (at_ : Usize), 8 - at_.val = fuel →
      Configured6.is_duplicate_loop six address at_ =
        ok ((((six.addresses.val.zip six.duplicate.val).take six.len.val).drop at_.val).any
          fun p => decide (p.1.address = address) && p.2) := by
  have places : (six.addresses.val.zip six.duplicate.val).length = 8 := by
    simp [List.length_zip]
  have size : CONFIGURED6 = ok 8#usize := by
    unfold CONFIGURED6 ADDRESSES
    obtain ⟨_, run, value⟩ := Library.ok_of_spec (Usize.mul_spec (x := 2#usize) (y := 4#usize) (by scalar_tac))
    rw [run]; exact congrArg ok (UScalar.eq_of_val_eq value)
  intro fuel
  induction fuel with
  | zero =>
    intro i rest
    have past : ¬ (i.val < 8) := by omega
    rw [Configured6.is_duplicate_loop, size]
    have none_ : ((six.addresses.val.zip six.duplicate.val).take six.len.val).drop i.val = [] :=
      List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
    rw [none_]
    have off : ¬ (i < 8#usize) := by scalar_tac
    simp only [bind_ok, off, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.any_nil]
  | succ fuel ih =>
    intro i rest
    rw [Configured6.is_duplicate_loop, size]
    by_cases more : i.val < six.len.val
    · have small : i.val < 8 := by omega
      obtain ⟨c, hc, hcv⟩ := Library.ok_of_spec (Array.index_usize_spec six.addresses i (by scalar_tac))
      obtain ⟨b, hb, hbv⟩ := Library.ok_of_spec (Array.index_usize_spec six.duplicate i (by scalar_tac))
      obtain ⟨next, hnext, hnextv⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have step : ((six.addresses.val.zip six.duplicate.val).take six.len.val).drop i.val =
          (c, b) :: ((six.addresses.val.zip six.duplicate.val).take six.len.val).drop next.val := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_take]; omega)]
        congr 1
        · simp [List.getElem_take, List.getElem_zip, hcv, hbv]
        · rw [hnextv]; rfl
      rw [step]
      simp only [bind_ok, show (i < six.len) by scalar_tac, show (i < 8#usize) by scalar_tac,
        decide_true, Bool.and_self, ↓reduceIte, hc, hb, List.any_cons]
      by_cases hit : (decide (c.address = address) && b) = true
      · simp [hit]
      · simp only [hit, Bool.false_eq_true, ↓reduceIte, Bool.false_or, hnext, bind_ok]
        exact ih next (by scalar_tac)
    · have none_ : ((six.addresses.val.zip six.duplicate.val).take six.len.val).drop i.val = [] :=
        List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
      rw [none_]
      simp [show ¬ (i < six.len) by scalar_tac]

/-- `Configured6::is_duplicate` answers `IpLayerHost.isDuplicate`. -/
theorem is_duplicate_effect (six : Configured6) (address : U128) :
    Configured6.is_duplicate six address = ok (IpLayerHost.isDuplicate six address) := by
  unfold Configured6.is_duplicate IpLayerHost.isDuplicate IpLayerHost.duplicateCidrs
  rw [is_duplicate_loop_from six address _ 0#usize rfl, show (0#usize : Usize).val = 0 from rfl, List.drop_zero]
  congr 1
  generalize ((six.addresses.val.zip six.duplicate.val).take six.len.val) = L
  induction L with
  | nil => rfl
  | cons p L ih =>
    rcases p with ⟨c, b⟩
    cases b <;> simp [ih]

/-- What `any_ip_ours6` answers, from what the calls it makes answer: `any_ip` is on, the address
is unicast, not reported duplicate, and the gateway of its route is an address the host holds. -/
theorem any_ip_ours6_answers (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U128} {unicast : Bool} {table : Slice routes.Route6}
    {gateway : Option U128} {own : U128 → Bool} (isUnicast : routes.is_unicast6 a = ok unicast)
    (tableRead : mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table)
    (lookedUp : routes.lookup6 table h.routes6_len h.default6 a h.now = ok gateway)
    (holds : ∀ g, gateway = some g → v6.Host.own6 mem h g = ok (own g)) :
    v6.Host.any_ip_ours6 mem h a = ok (h.config.any_ip && unicast && !IpLayerHost.isDuplicate h.six a && gateway.any own) := by
  unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at
  rw [is_duplicate_effect]
  cases h.config.any_ip <;> cases unicast <;> cases IpLayerHost.isDuplicate h.six a <;> cases gateway <;> simp_all

end IpEffect

namespace IpLayerAnyIpOff

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

/-- `any_ip` off takes nothing in. -/
theorem any_ip_ours4_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U32)
    (off : h.config.any_ip = false) : v4.Host.any_ip_ours4 mem h a = ok false := by
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at
  simp [off]

/-- `any_ip` off takes nothing in. -/
theorem any_ip_ours6_off (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (a : U128)
    (off : h.config.any_ip = false) : v6.Host.any_ip_ours6 mem h a = ok false := by
  unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at
  simp [off]

end IpLayerAnyIpOff

namespace IpLayerRoutes

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- An address `any_ip` takes in is unicast, and its route leads to a gateway
the host holds, with `any_ip` on. -/
theorem any_ip_ours4_taken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U32}
    (taken : v4.Host.any_ip_ours4 mem h a = ok true) :
    h.config.any_ip = true ∧ routes.is_unicast4 a = ok true ∧
      ∃ table gateway, mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref h.routes4 = ok table ∧
        routes.lookup4 table h.routes4_len h.default4 a h.now = ok (some gateway) ∧
        Host.holds4 mem h gateway = ok true := by
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at at taken
  split at taken
  · rename_i anyIp
    obtain ⟨_, unicast, taken⟩ := Library.bind_ok_inv taken
    split at taken
    · rename_i onlyUnicast
      obtain ⟨table, tableRead, taken⟩ := Library.bind_ok_inv taken
      obtain ⟨next, lookedUp, taken⟩ := Library.bind_ok_inv taken
      cases next with
      | none => simp at taken
      | some gateway =>
        rw [onlyUnicast] at unicast
        exact ⟨anyIp, unicast, table, gateway, tableRead, lookedUp, taken⟩
    · simp at taken
  · simp at taken

/-- An address `any_ip` takes in is unicast, not a duplicate, and its route leads to a gateway
the host holds, with `any_ip` on. -/
theorem any_ip_ours6_taken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {a : U128}
    (taken : v6.Host.any_ip_ours6 mem h a = ok true) :
    h.config.any_ip = true ∧ routes.is_unicast6 a = ok true ∧
      IpLayerHost.isDuplicate h.six a = false ∧
      ∃ table gateway, mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref h.routes6 = ok table ∧
        routes.lookup6 table h.routes6_len h.default6 a h.now = ok (some gateway) ∧
        v6.Host.own6 mem h gateway = ok true := by
  unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at at taken
  split at taken
  · rename_i anyIp
    obtain ⟨_, unicast, taken⟩ := Library.bind_ok_inv taken
    split at taken
    · rename_i onlyUnicast
      rw [IpEffect.is_duplicate_effect, bind_ok] at taken
      split at taken
      · simp at taken
      · rename_i notDup
        obtain ⟨table, tableRead, taken⟩ := Library.bind_ok_inv taken
        obtain ⟨next, lookedUp, taken⟩ := Library.bind_ok_inv taken
        cases next with
        | none => simp at taken
        | some gateway =>
          rw [onlyUnicast] at unicast
          exact ⟨anyIp, unicast, Bool.eq_false_iff.mpr notDup, table, gateway, tableRead, lookedUp, taken⟩
    · simp at taken
  · simp at taken

end IpLayerRoutes

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem any_ip_ours4_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    v4.Host.any_ip_ours4 mem a x = v4.Host.any_ip_ours4 mem b x := by
  unfold v4.Host.any_ip_ours4 v4.Host.any_ip_ours4_at
  simp only [same.config, same.routes4, same.routes4_len, same.default4, same.now, holds4_reads mem same]

theorem any_ip_ours6_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U128) :
    v6.Host.any_ip_ours6 mem a x = v6.Host.any_ip_ours6 mem b x := by
  unfold v6.Host.any_ip_ours6 v6.Host.any_ip_ours6_at
  simp only [IpEffect.is_duplicate_effect, isDuplicate, same.duplicates,
    same.config, same.routes6, same.routes6_len, same.default6, same.now, own6_reads mem same]

end IpLayerHost
