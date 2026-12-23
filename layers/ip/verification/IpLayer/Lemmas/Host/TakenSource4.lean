import IpLayer.Lemmas.Host.IsDirect4Loop
import IpLayer.Effect.Host.AnyIp

/-! # What is on-link from an IPv4 address the host only takes in

Under `any_ip` the host sends from addresses it does not hold. Such an
address has no prefix of its own: from it, itself and every address on a
network of the host are on-link (`takenDirect4`). `OwnSource4` says an
address is not one of these, so its own prefix decides. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerHost

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- Whether `address` is on a network of one of the host's addresses. -/
def onNet4 (addresses : List Cidr4) (address : U32) : Bool :=
  addresses.any fun e =>
    decide ((e.address.bv &&& maskOf e.«prefix».val) = (address.bv &&& maskOf e.«prefix».val))

/-- What is on-link from `src`, an address the host takes in and does not hold. -/
def takenDirect4 (addresses : List Cidr4) (src dst : U32) : Bool :=
  !addresses.any (fun c => decide (c.address = src)) && (decide (src = dst) || onNet4 addresses dst)

/-- `any_ip` does not take `src` in, or the host holds it. -/
def OwnSource4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (src : U32) : Prop :=
  ∃ taken, v4.Host.any_ip_ours4 mem h src = ok taken ∧ (taken = true → Host.holds4 mem h src = ok true)

/-- With `any_ip` off no address is only taken in. -/
theorem OwnSource4.of_off (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (off : h.config.any_ip = false) (src : U32) :
    OwnSource4 mem h src :=
  ⟨false, IpLayerAnyIpOff.any_ip_ours4_off mem h src off, fun no => Bool.noConfusion no⟩

private theorem on_arrival_net_loop_spec (len : Usize) (gw : U32) (s : Slice Cidr4)
    (hle : len.val ≤ s.length) :
    ∀ (n : Nat) (k : Usize) (hit : Bool), len.val - k.val ≤ n →
      v4.on_arrival_net_loop len gw s k hit ⦃ b =>
        b = (hit || ((s.val.take len.val).drop k.val).any
          (fun e => decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val)))) ⦄ := by
  intro n
  induction n with
  | zero =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    have hge : ¬ (k < len) := by scalar_tac
    simp only [hge]
    have hnil : (s.val.take len.val).drop k.val = [] := by
      rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; omega
    simp [hnil]
  | succ n ih =>
    intro k hit hk
    rw [v4.on_arrival_net_loop]
    cases hit with
    | true => simp [WP.spec_ok]
    | false =>
      by_cases hlt : k < len
      · simp only [hlt, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, ↓reduceIte]
        have hklt : k.val < s.length := by scalar_tac
        have hkl : k.val < (s.val.take len.val).length := by
          rw [List.length_take]; simp only [Slice.length] at hle; scalar_tac
        have hdrop : (s.val.take len.val).drop k.val =
            s.val[k.val] :: (s.val.take len.val).drop (k.val + 1) := by
          rw [List.drop_eq_getElem_cons hkl, List.getElem_take]
        step with Slice.index_usize_spec s k hklt as ⟨e, he⟩
        step with mask4_spec e.«prefix» as ⟨m, hm⟩
        simp only [lift, bind_ok]
        have heq_iff : ((e.address &&& m) = (gw &&& m)) ↔
            (e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val) := by
          constructor
          · intro h; rw [← hm]; exact congrArg UScalar.bv h
          · intro h; exact UScalar.eq_of_val_eq (by show (e.address &&& m).bv.toNat = (gw &&& m).bv.toNat; simpa [UScalar.bv_and, hm] using congrArg BitVec.toNat h)
        let hit1 : Bool := decide ((e.address.bv &&& maskOf e.«prefix».val) = (gw.bv &&& maskOf e.«prefix».val))
        have hite : (if (e.address &&& m) = (gw &&& m) then ok true else ok false) = ok hit1 := by
          by_cases h1 : (e.address &&& m) = (gw &&& m)
          · simp [h1, hit1, heq_iff.mp h1]
          · simp [h1, hit1, mt heq_iff.mpr h1]
        rw [hite, bind_ok]
        step as ⟨at1, hat1⟩
        apply WP.spec_mono (ih at1 hit1 (by omega))
        intro b hb
        rw [hb, hdrop, List.any_cons, ← he, hat1]
        simp [hit1]
      · simp only [hlt]
        have hnil : (s.val.take len.val).drop k.val = [] := by
          rw [List.drop_eq_nil_iff, List.length_take]; simp only [Slice.length] at hle; scalar_tac
        simp [hnil]

theorem on_arrival_net_eq (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (s4 : Slice Cidr4)
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok s4)
    (fits : host.v4_len.val ≤ s4.length) (address : U32) :
    v4.on_arrival_net mem host address ⦃ b =>
      b = onNet4 (s4.val.take host.v4_len.val) address ⦄ := by
  unfold v4.on_arrival_net onNet4
  rw [read, bind_ok]
  have loop := on_arrival_net_loop_spec host.v4_len address s4 fits host.v4_len.val 0#usize false (by simp)
  simpa using loop

theorem on_arrival_net_reads (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (same : SameRouting a b) (x : U32) :
    v4.on_arrival_net mem a x = v4.on_arrival_net mem b x := by
  unfold v4.on_arrival_net; rw [same.v4, same.v4_len]

end IpLayerHost
