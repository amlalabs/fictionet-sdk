import StackProofs.Top.Glue.PollAnyIpNextHop4
import StackProofs.Top.Glue.PollAnyIpClass4

/-! The native address class of an IPv4 datagram is the RFC one at the configuration that
takes in what the datagram needs (`arrivesFor4`), with `any_ip` on or off. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What a datagram from `source` to `destination` needs the host to take in: the destination,
as the source of an answer, if the host does not hold it, it is no broadcast address of the
host's networks, and the host accepts the datagram's source. -/
def _root_.IpLayerTop.IpAdmissionView.arrivesFor4 (view : IpAdmissionView) (source destination : U32) : TakenAddress :=
  if !bcastHop4 view.addresses4 destination && (view.config.loopback || !view.holds4 source) then
    view.takenFrom4 destination source
  else {}

private theorem header_addresses {w : List UInt8} (long : 20 ≤ w.length) {s d : U32}
    (source : s.val = v4Src w) (destination : d.val = v4Dst w) :
    source4 w = natBytes 4 s.val ∧ destination4 w = natBytes 4 d.val := by
  constructor
  · have four : (source4 w).length = 4 := by simp [source4, slice]; omega
    rw [← natBytes_addr4 (source4 w) four]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have value : beNat (source4 w) 0 4 = s.val := by
      rw [source]; unfold source4 v4Src be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [value, Nat.mod_eq_of_lt (u32_lt s)]
  · have four : (destination4 w).length = 4 := by simp [destination4, slice]; omega
    rw [← natBytes_addr4 (destination4 w) four]; congr 1
    simp only [addr4, BitVec.toNat_ofNat]
    have value : beNat (destination4 w) 0 4 = d.val := by
      rw [destination]; unfold destination4 v4Dst be32
      simp only [beNat, slice, byteAt, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp [List.getElem?_take, List.getElem?_drop]
    rw [value, Nat.mod_eq_of_lt (u32_lt d)]

open scoped Classical in
/-- The native class of the datagram `w`: it is for the host when RFC 1122 says so of the
host that takes in `arrivesFor4`, for one of its own addresses when it is for that one, and
a broadcast or multicast as for the host as it is. -/
theorem addressed4_taking {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    {e6 : List Cidr6} {g4 : List U32} {g6 : List U128} {mtu : Usize} {timeout : U64}
    (reads : IpAdmissionReads mem host view)
    (valid : ConfigOk { view.config with mtu, reassembly_timeout_ms := timeout, any_ip := false } view.addresses4 e6 g4 g6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    {w : List UInt8} (long : 20 ≤ w.length) {s d : U32} (source : s.val = v4Src w)
    (destination : d.val = v4Dst w) (link : fictionet_interface_packets.LinkCast) :
    let cfg := hostConfigTaking (hostOf view.config view.addresses4 e6 g4 g6) (view.arrivesFor4 s d)
    ∃ cast, v4.Host.addressed4 mem host s d link = ok cast ∧ cast ≠ .Acquiring ∧
      (cast ≠ .Not ↔ Addressed4 cfg w (castOf link)) ∧
      (cast = .Ours ↔ Addressed4 cfg w (castOf link) ∧ cfg.local4 (destination4 w) = true ∧
        link ≠ .Broadcast) ∧
      (cast = .Broadcast ↔ Addressed4 cfg w (castOf link) ∧ IsBcast4 view.addresses4 d ∧
        ¬ IsLocal4 view.addresses4 d) ∧
      (cast = .Multicast ↔ Addressed4 cfg w (castOf link) ∧ IsGroup4 g4 d ∧
        ¬ IsLocal4 view.addresses4 d ∧ ¬ IsBcast4 view.addresses4 d) := by
  intro cfg
  obtain ⟨sourceIs, destinationIs⟩ := header_addresses long source destination
  have spec := addressed4_iff_spec
    { view.config with mtu, reassembly_timeout_ms := timeout, any_ip := false } view.addresses4 e6 g4 g6 valid w long
    s d source destination link
  refine ⟨_, addressed4_any_ip reads valid groupsLen groups s d link, ?_⟩
  have local_ : (view.holds4 d = true) ↔ IsLocal4 view.addresses4 d := by
    simp only [IpAdmissionView.holds4, IsLocal4, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, m, h⟩ => ⟨e, m, by rw [h]⟩, fun ⟨e, m, h⟩ => ⟨e, m, UScalar.eq_of_val_eq h⟩⟩
  have same (cast : StackBoundary.LinkCast) :
      Addressed4 (hostOf { view.config with mtu, reassembly_timeout_ms := timeout, any_ip := false } view.addresses4 e6 g4 g6) w cast =
        Addressed4 (hostOf view.config view.addresses4 e6 g4 g6) w cast := rfl
  simp only [same] at spec
  have broadcast_ : IsBcast4 view.addresses4 d ↔ d.val = 0 ∨ bcastHop4 view.addresses4 d = true := by
    simp only [IsBcast4, bcastHop4, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    tauto
  have own : ¬ SrcBad4 view.addresses4 view.config.loopback s d →
      view.config.loopback = true ∨ view.holds4 s = false := by
    intro fine
    cases loop : view.config.loopback with
    | true => exact .inl rfl
    | false =>
      refine .inr (Bool.eq_false_iff.mpr fun held => fine (.inr (.inr (.inr ?_))))
      simp only [IpAdmissionView.holds4, List.any_eq_true, decide_eq_true_eq] at held
      obtain ⟨e, m, h⟩ := held
      exact ⟨e, m, .inr ⟨loop, by rw [h]⟩⟩
  by_cases needs : view.takes4 d = true ∧ view.holds4 d = false ∧ bcastHop4 view.addresses4 d = false ∧
      (view.config.loopback = true ∨ view.holds4 s = false)
  · obtain ⟨takes, notHeld, notBroadcast, accepted⟩ := needs
    have unicast : unicastSource4 d = true := by
      simp only [IpAdmissionView.takes4, Bool.and_eq_true] at takes; exact takes.1.2
    simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
    obtain ⟨⟨notZero, notLoop⟩, low⟩ := unicast
    have takenIs : view.arrivesFor4 s d =
        { v4 := some d, connected := takenDirect4 view.addresses4 d s } := by
      have chosen : (!bcastHop4 view.addresses4 d && (view.config.loopback || !view.holds4 s)) = true := by
        simp only [notBroadcast, Bool.not_false, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true']
        exact accepted
      rw [IpAdmissionView.arrivesFor4, ite_eq_left chosen, IpAdmissionView.takenFrom4, takes, notHeld]
      rfl
    have noLocal : ¬ IsLocal4 view.addresses4 d := fun h => by rw [local_.mpr h] at notHeld; cases notHeld
    have noBroadcast : ¬ IsBcast4 view.addresses4 d := fun h => by
      rcases broadcast_.mp h with zero | named
      · exact notZero (by rw [zero]; rfl)
      · rw [named] at notBroadcast; cases notBroadcast
    have noGroup : ¬ IsGroup4 g4 d := by
      rintro (all | member)
      · omega
      · have := (valid.groups4_ok d member).1; omega
    have here : cfg.local4 (natBytes 4 d.val) = true := by
      show (_ || (view.arrivesFor4 s d).names4 (natBytes 4 d.val)) = true
      rw [takenIs]; simp [TakenAddress.names4]
    have addressed : Addressed4 cfg w (castOf link) ↔
        ¬ SrcBad4 view.addresses4 view.config.loopback s d ∧ link ≠ .Broadcast := by
      have destined : destined4 cfg (natBytes 4 d.val) = true := by
        unfold destined4
        rw [here, Bool.true_or, Bool.true_or, Bool.and_true, Bool.not_eq_true', Bool.eq_false_iff]
        exact fun h => notLoop ((loopback4_natBytes d).mp h)
      have sourceOk : validSource4InProfile cfg (natBytes 4 s.val) cfg.rejectOwnSource4 = true ↔
          ¬ SrcBad4 view.addresses4 view.config.loopback s d := by
        have open_ : cfg.rejectOwnSource4 = false := by
          show (_ && (view.arrivesFor4 s d).v4.isNone) = false
          rw [takenIs]; simp
        rw [open_, validSource4InProfile_unrestricted]
        show validSource4 (hostOf view.config view.addresses4 e6 g4 g6) (natBytes 4 s.val) = true ↔ _
        rw [validSource4_hostOf_iff]
        refine not_congr ⟨?_, ?_⟩
        · rintro (h | h | ⟨e, m, h⟩)
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr ⟨e, m, .inl h⟩))
        · rintro (h | h | h | ⟨e, m, h | ⟨off, h⟩⟩)
          · exact .inl h
          · exact .inr (.inl h)
          · exact absurd h notLoop
          · exact .inr (.inr ⟨e, m, h⟩)
          · exfalso
            rcases accepted with on | none_
            · rw [off] at on; cases on
            · have held : view.holds4 s = true := by
                simp only [IpAdmissionView.holds4, List.any_eq_true, decide_eq_true_eq]
                exact ⟨e, m, UScalar.eq_of_val_eq h⟩
              rw [held] at none_; cases none_
      have far : (broadcastTo4 cfg (natBytes 4 d.val) || multicast4 (natBytes 4 d.val)) = false := by
        rw [Bool.or_eq_false_iff]
        refine ⟨Bool.eq_false_iff.mpr fun h => noBroadcast ?_, Bool.eq_false_iff.mpr fun h => ?_⟩
        · exact (broadcastTo4_hostOf_iff view.config view.addresses4 e6 g4 g6 d).mp h
        · have := (multicast4_natBytes d).mp h; omega
      have link_ : castOf link = .broadcast ↔ link = .Broadcast := by cases link <;> simp [castOf]
      unfold Addressed4
      rw [sourceIs, destinationIs, destined, sourceOk, far, link_]
      simp
    rw [addressed, destinationIs, here]
    by_cases bad : SrcBad4 view.addresses4 view.config.loopback s d
    · simp [bad]
    · cases link <;> simp [bad, noLocal, noBroadcast, noGroup, takes]
  · have nothing : view.arrivesFor4 s d = {} := by
      rw [IpAdmissionView.arrivesFor4]
      split
      swap
      · rfl
      rename_i open_
      rw [IpAdmissionView.takenFrom4, ite_eq_right]
      intro both
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at open_ both
      exact needs ⟨both.1, both.2, open_.1, open_.2⟩
    have plain : cfg = hostOf view.config view.addresses4 e6 g4 g6 := by
      show hostConfigTaking _ (view.arrivesFor4 s d) = _; rw [nothing, hostConfigTaking_none]
    rw [plain, destinationIs, local4_hostOf_iff]
    have base : (if view.takes4 d = true ∧ link ≠ .Broadcast then v4.Cast4.Ours else .Not) = .Not ∨
        SrcBad4 view.addresses4 view.config.loopback s d ∨ IsLocal4 view.addresses4 d ∨
        IsBcast4 view.addresses4 d := by
      by_cases bad : SrcBad4 view.addresses4 view.config.loopback s d
      · exact .inr (.inl bad)
      by_cases held : IsLocal4 view.addresses4 d
      · exact .inr (.inr (.inl held))
      by_cases broadcast : IsBcast4 view.addresses4 d
      · exact .inr (.inr (.inr broadcast))
      refine .inl (ite_eq_right fun h => needs ⟨h.1, Bool.eq_false_iff.mpr (mt local_.mp held),
        Bool.eq_false_iff.mpr fun named => broadcast (broadcast_.mpr (.inr named)), own bad⟩)
    obtain ⟨nonNot, ours, broadcast, multicast⟩ := spec
    have equal : (if SrcBad4 view.addresses4 view.config.loopback s d then v4.Cast4.Not
        else if IsLocal4 view.addresses4 d then final4F g4 d .Ours link
        else if IsBcast4 view.addresses4 d then .Broadcast
        else if IsGroup4 g4 d then .Multicast
        else if view.takes4 d = true ∧ link ≠ .Broadcast then .Ours else .Not) =
        (if SrcBad4 view.addresses4 view.config.loopback s d then v4.Cast4.Not
        else if IsLocal4 view.addresses4 d then final4F g4 d .Ours link
        else if IsBcast4 view.addresses4 d then .Broadcast
        else if IsGroup4 g4 d then .Multicast else .Not) := by
      rcases base with h | h | h | h
      · rw [h]
      all_goals simp only [h, ↓reduceIte]
    rw [equal]
    exact ⟨by split_ifs <;> cases link <;> simp [final4F], nonNot, ours, broadcast, multicast⟩

#print axioms addressed4_taking

end StackGlue.Poll
