import LinkWire
import CodecMeaning.ByteFacts

namespace LinkNdAddressFacts

open Aeneas.Std Wire LinkWire

def AddressValid (body : Link.Nd.Body) (source destination : Link.Nd.Ip6) : Prop :=
  match body with
  | .rs => True
  | .ra .. => Link.Nd.isLinkLocal source = true
  | .ns target => Link.Nd.isMulticast target = false ∧
      (Link.Nd.isUnspecified source = true → Link.Nd.isSolicitedNode destination = true)
  | .na _ solicited _ target => Link.Nd.isMulticast target = false ∧
      (solicited = true → Link.Nd.isMulticast destination = false)
  | .redirect target dest => Link.Nd.isLinkLocal source = true ∧
      Link.Nd.isMulticast dest = false ∧ (Link.Nd.isLinkLocal target = true ∨ target = dest)

theorem commonBroken_address_valid (kind : Link.Nd.Kind) (ip : Link.Nd.IpFields)
    (data : Link.Bytes) (hfull : kind.fixedLen ≤ data.length)
    (hvalid : Link.Nd.commonBroken kind ip data = []) :
    AddressValid (Link.Nd.bodyOf kind data) ip.src ip.dst := by
  have notShort : ¬ data.length < kind.fixedLen := by omega
  unfold Link.Nd.commonBroken at hvalid
  simp only [notShort, ↓reduceIte] at hvalid
  generalize hbody : Link.Nd.bodyOf kind data = body at *
  cases body <;> simp_all [AddressValid, Link.Nd.brokenIf]
  all_goals simp_all only [Bool.eq_false_iff]
  all_goals tauto

#print axioms commonBroken_address_valid

theorem unspecified_value (address : Link.Nd.Ip6) :
    Link.Nd.isUnspecified address = true ↔ beNat (address.toList.map Link.toWire) = 0 := by
  rw [beNat_zero_iff]
  simp only [Link.Nd.isUnspecified, List.all_eq_true, beq_iff_eq, List.forall_mem_map]
  apply forall_congr'
  intro b
  apply imp_congr_right
  intro _
  constructor
  · intro h
    subst b
    rfl
  · intro h
    have value := congrArg UScalar.val h
    exact UInt8.toNat_inj.mp value

theorem unspecified (n : Nat) (h : n < 2 ^ 128) :
    Link.Nd.isUnspecified (ip6 n) = decide (n = 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [unspecified_value, ip6_value n h, decide_eq_true_eq]

theorem multicast (n : Nat) (h : n < 2 ^ 128) :
    Link.Nd.isMulticast (ip6 n) = decide (n / 2 ^ 120 = 255) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Link.Nd.isMulticast, beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]
  rw [ip6_byte_val n 0 (by decide)]
  change (n / 1329227995784915872903807060280344576) % 256 = 255 ↔ _
  have bound : n / 1329227995784915872903807060280344576 < 256 := by omega
  rw [Nat.mod_eq_of_lt bound]
  rfl

theorem linkLocal (n : Nat) (h : n < 2 ^ 128) :
    Link.Nd.isLinkLocal (ip6 n) = decide (n / 2 ^ 118 = 1018) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Link.Nd.isLinkLocal, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    ← UInt8.toNat_inj]
  rw [ip6_byte_val n 0 (by decide), ip6_byte_val n 1 (by decide)]
  change (n / 1329227995784915872903807060280344576) % 256 = 254 ∧
      (n / 5192296858534827628530496329220096 % 256) / 64 = 2 ↔
    n / 332306998946228968225951765070086144 = 1018
  omega

theorem mask_linkLocal (address : Link.Nd.Ip6) (length : Nat) (h : 10 ≤ length) :
    Link.Nd.isLinkLocal (Link.Nd.maskPrefix address length) = Link.Nd.isLinkLocal address := by
  have first := UInt8.toNat_lt_size address[0]
  have second := UInt8.toNat_lt_size address[1]
  apply Bool.eq_iff_iff.mpr
  simp only [Link.Nd.isLinkLocal, Bool.and_eq_true, beq_iff_eq, ← UInt8.toNat_inj]
  by_cases full : 16 ≤ length
  · simp [Link.Nd.maskPrefix, show 8 ≤ length by omega, full,
      Nat.mod_eq_of_lt first, Nat.mod_eq_of_lt second]
  · have cases : length = 10 ∨ length = 11 ∨ length = 12 ∨ length = 13 ∨
        length = 14 ∨ length = 15 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Link.Nd.maskPrefix, Nat.mod_eq_of_lt first] <;> omega

#print axioms mask_linkLocal

def solicitedPrefix : List UInt8 := [255, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 255]

theorem solicited_prefix (address : Link.Nd.Ip6) :
    (Link.Nd.solicitedNode address).toList.take 13 = solicitedPrefix := by
  simp [Link.Nd.solicitedNode, Vector.toList_ofFn, List.ofFn_succ, solicitedPrefix]

theorem solicitedNode_iff_prefix (address : Link.Nd.Ip6) :
    Link.Nd.isSolicitedNode address = true ↔ address.toList.take 13 = solicitedPrefix := by
  simp only [Link.Nd.isSolicitedNode, beq_iff_eq]
  constructor
  · intro h
    rw [← h]
    exact solicited_prefix _
  · intro h
    ext i hi
    by_cases hpref : i < 13
    · have equal := congrArg (fun bytes : List UInt8 => bytes[i]?) h
      simp only [List.getElem?_take, hpref, ↓reduceIte] at equal
      have bound : i < address.toList.length := by simp; omega
      rw [List.getElem?_eq_getElem bound] at equal
      unfold solicitedPrefix at equal
      simp only [Link.Nd.solicitedNode, Vector.getElem_ofFn, hpref, ↓reduceIte]
      rw [List.getD_eq_getElem?_getD, ← equal]
      simp
    · simp [Link.Nd.solicitedNode, hpref]

theorem solicited (n : Nat) (h : n < 2 ^ 128) :
    Link.Nd.isSolicitedNode (ip6 n) = decide (n / 2 ^ 24 = 20203800411157048776491156898303) := by
  apply Bool.eq_iff_iff.mpr
  rw [solicitedNode_iff_prefix, decide_eq_true_eq]
  have value : beNat (((ip6 n).toList.take 13).map Link.toWire) = n / 2 ^ 24 := by
    rw [List.map_take, beNat_take, ip6_value n h]
    simp
  have size : (((ip6 n).toList.take 13).map Link.toWire).length = 13 := by simp
  constructor
  · intro equal
    rw [equal] at value
    exact value.symm
  · intro equal
    have bytes : (((ip6 n).toList.take 13).map Link.toWire) = solicitedPrefix.map Link.toWire := by
      rw [← beBytes_beNat (((ip6 n).toList.take 13).map Link.toWire), size, value, equal]
      decide
    have invert (bytes : List UInt8) : (bytes.map Link.toWire).map Link.ofWire = bytes := by
      rw [List.map_map]
      exact List.map_id _
    have same := congrArg (List.map Link.ofWire) bytes
    simpa only [invert] using same

#print axioms solicited_prefix
#print axioms solicitedNode_iff_prefix
#print axioms solicited

#print axioms multicast
#print axioms linkLocal
#print axioms unspecified_value
#print axioms unspecified

end LinkNdAddressFacts
