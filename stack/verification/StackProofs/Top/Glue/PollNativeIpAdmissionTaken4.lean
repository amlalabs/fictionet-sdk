import StackProofs.Top.Glue.PollNativeIpAdmissionRecheck
import FictionetLayerIp

/-! An IPv4 destination the host takes as its own is an address it sends from, and
the address `source_for_error4` picks is that one or one the host holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- An address the host takes under `any_ip` is one it sends from, unless it is the
directed broadcast of a network of the host. -/
theorem IpAdmissionReads.sends4_of_taken (reads : IpAdmissionReads mem host view) {address : U32}
    (taken : v4.Host.any_ip_ours4 mem host address = ok true)
    (narrow : ∀ cidr ∈ view.addresses4, ¬ (cidr.«prefix».val < 31 ∧ (directed cidr).toNat = address.val)) :
    view.sends4 address = true := by
  have takes := Library.ok_inj ((reads.takes4_run address).symm.trans taken)
  have unicast : unicastSource4 address = true := by
    unfold IpAdmissionView.takes4 at takes
    simp only [Bool.and_eq_true] at takes
    exact takes.1.2
  have small : address.val ≠ 4294967295 := by
    unfold unicastSource4 at unicast
    simp only [Bool.and_eq_true, decide_eq_true_eq] at unicast
    omega
  have quiet : bcastHop4 view.addresses4 address = false := by
    unfold bcastHop4
    rw [Bool.or_eq_false_iff, List.any_eq_false]
    exact ⟨decide_eq_false small, fun cidr inside => by simpa using narrow cidr inside⟩
  rw [IpAdmissionView.sends4, takes, quiet]
  simp

/-- A place of the address table below its count is an entry of the reading. -/
private theorem place4 (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr4} {at_ : Usize} {cidr : Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (found : Slice.index_usize slice at_ = ok cidr) (active : at_ < host.v4_len) :
    view.addresses4[at_.val]? = some cidr := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses4
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v4_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  rw [same, List.getElem?_take_of_lt below, List.getElem?_eq_getElem inside, value]

/-- A place of the address table below its count holds an address the host sends from. -/
theorem IpAdmissionReads.holds4_of_place (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr4} {at_ : Usize} {cidr : Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (active : at_ < host.v4_len) (found : Slice.index_usize slice at_ = ok cidr) :
    view.holds4 cidr.address = true := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses4
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v4_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  have member : cidr ∈ view.addresses4 := by
    rw [same, value]
    exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega, by
      rw [List.getElem_take]⟩
  exact List.any_eq_true.mpr ⟨cidr, member, decide_eq_true rfl⟩

/-- An address held is one sent from. -/
theorem _root_.IpLayerTop.IpAdmissionView.sends4_of_held {address : U32} (held : view.holds4 address = true) :
    view.sends4 address = true := by
  rw [IpAdmissionView.sends4, held, Bool.true_or]

private theorem cursor_step {cursor stop next : Usize} (active : cursor < stop)
    (stepped : cursor + 1#usize = ok next) : stop.val - next.val < stop.val - cursor.val := by
  have below : cursor.val < stop.val := active
  have sum := UScalar.add_equiv cursor 1#usize
  rw [stepped] at sum
  have one : (1#usize : Usize).val = 1 := rfl
  have := sum.2.1
  omega

private theorem classify4_ours {cast : v4.Cast4} {cidr : Cidr4} {destination : U32}
    (run : v4.classify4 cast cidr destination = ok .Ours) : cast = .Ours ∨ cidr.address = destination := by
  unfold v4.classify4 at run
  cases cast <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  · exact .inl rfl
  · cases Library.ok_inj run
  · cases Library.ok_inj run
  · split at run
    · exact .inr ‹_›
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · split at run <;> cases Library.ok_inj run
  · cases Library.ok_inj run

/-- A destination still of no class after a network is not its directed broadcast. -/
private theorem classify4_not {cast : v4.Cast4} {cidr : Cidr4} {destination : U32}
    (run : v4.classify4 cast cidr destination = ok .Not) :
    cast = .Not ∧ ¬ (cidr.«prefix».val < 31 ∧ (directed cidr).toNat = destination.val) := by
  unfold v4.classify4 at run
  cases cast <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run
  · cases Library.ok_inj run
  · cases Library.ok_inj run
  · cases Library.ok_inj run
  · split at run
    · cases Library.ok_inj run
    · obtain ⟨answer, broadcast, meaning⟩ := ok_of_spec (broadcast_of_spec cidr)
      rw [broadcast, bind_ok] at run
      refine ⟨rfl, fun ⟨short, same⟩ => ?_⟩
      cases answer with
      | none => exact meaning short
      | some value =>
        have here : value = destination := UScalar.eq_of_val_eq (by
          rw [← same, ← meaning.2]; rfl)
        simp only [here, ↓reduceIte, ok.injEq, reduceCtorEq] at run
  · cases Library.ok_inj run

private theorem any_ip_tail {destination : U32} {link : fictionet_interface_packets.LinkCast}
    (run : (if host.config.any_ip then do
        let far ← match link with
          | .Unicast => ok false
          | .Multicast => ok false
          | .Broadcast => ok true
        if far then ok v4.Cast4.Not
        else do
          let taken ← v4.Host.any_ip_ours4 mem host destination
          if taken then ok v4.Cast4.Ours else ok v4.Cast4.Not
      else ok v4.Cast4.Not) = ok v4.Cast4.Ours) :
    v4.Host.any_ip_ours4 mem host destination = ok true := by
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · simp only [ok.injEq, reduceCtorEq] at run
    · obtain ⟨answer, asked, run⟩ := Library.bind_ok_inv run
      cases answer with
      | true => exact asked
      | false => simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, reduceCtorEq] at run
  · simp only [ok.injEq, reduceCtorEq] at run

private theorem addressed4_loop_ours (reads : IpAdmissionReads mem host view)
    {source destination : U32} {link : fictionet_interface_packets.LinkCast} {slice : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice) :
    ∀ (fuel : Nat) (cast : v4.Cast4) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      (cast = .Ours → view.sends4 destination = true) →
      (cast = .Not → ∀ (place : Nat) (cidr : Cidr4), place < cursor.val →
        view.addresses4[place]? = some cidr →
        ¬ (cidr.«prefix».val < 31 ∧ (directed cidr).toNat = destination.val)) →
      v4.Host.addressed4_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max
        host.routes4_len host.routes6_len host.now host.last4_until host.last6_until
        host.routes4 host.routes6 host.want_wake host.redirect4_src host.redirect4_dst
        host.redirect4_tos host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4 host.has_pmtu6
        host.ident4 host.ident4_wake host.link_mtu6 host.six host.acquiring4 host.pmtu4
        host.address_limits host.route_limits source destination link cast slice cursor = ok .Ours →
      view.sends4 destination = true := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cast cursor enough known narrow run
    rw [v4.Host.addressed4_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨allowed, _, run⟩ := Library.bind_ok_inv run
      split at run
      · obtain ⟨cast', classified, run⟩ := Library.bind_ok_inv run
        obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        refine ih _ (Nat.lt_of_lt_of_le (cursor_step active stepped) enough) cast' next
          (Nat.le_refl _) (fun ours => ?_) (fun none_ place other low there => ?_) run
        · rw [ours] at classified
          rcases classify4_ours classified with before | here
          · exact known before
          · rw [← here]; exact IpAdmissionView.sends4_of_held (reads.holds4_of_place read active found)
        · rw [none_] at classified
          obtain ⟨before, notHere⟩ := classify4_not classified
          have sum := UScalar.add_equiv cursor 1#usize
          rw [stepped] at sum
          have one : (1#usize : Usize).val = 1 := rfl
          have up := sum.2.1
          by_cases last : place = cursor.val
          · rw [last, place4 reads read found active] at there
            obtain rfl := Option.some.inj there
            exact notHere
          · exact narrow before place other (by omega) there
      · cases Library.ok_inj run
    · rename_i done
      have all (none_ : cast = .Not) : ∀ cidr ∈ view.addresses4,
          ¬ (cidr.«prefix».val < 31 ∧ (directed cidr).toNat = destination.val) := by
        intro cidr inside
        obtain ⟨place, there⟩ := List.mem_iff_getElem?.mp inside
        refine narrow none_ place cidr ?_ there
        have short := (List.getElem?_eq_some_iff.mp there).1
        obtain ⟨_, _, _, same⟩ := reads.addresses4
        rw [same, List.length_take] at short
        have past : ¬ cursor.val < host.v4_len.val := done
        omega
      obtain ⟨ours, isOurs, run⟩ := Library.bind_ok_inv run
      cases cast with
      | Ours => exact known rfl
      | Broadcast | Multicast | Acquiring =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Library.ok_inj isOurs |>.symm,
          ok.injEq, reduceCtorEq] at run
      | Not =>
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, Library.ok_inj isOurs |>.symm] at run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        split at run
        · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          split at run
          · simp only [ok.injEq, reduceCtorEq] at run
          · exact reads.sends4_of_taken (any_ip_tail run) (all rfl)
        · exact reads.sends4_of_taken (any_ip_tail run) (all rfl)

/-- A destination `addressed4` takes as the host's own is an address it sends from. -/
theorem IpAdmissionReads.sends4_of_ours (reads : IpAdmissionReads mem host view)
    {source destination : U32} {link : fictionet_interface_packets.LinkCast}
    (run : v4.Host.addressed4 mem host source destination link = ok .Ours) :
    view.sends4 destination = true := by
  unfold v4.Host.addressed4 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · cases Library.ok_inj run
  · obtain ⟨cast, first, run⟩ := Library.bind_ok_inv run
    obtain ⟨slice, read, run⟩ := Library.bind_ok_inv run
    refine addressed4_loop_ours reads read _ cast 0#usize (Nat.le_refl _) (fun ours => ?_)
      (fun _ _ _ low => absurd low (Nat.not_lt_zero _)) run
    rw [ours] at first
    split at first
    · cases Library.ok_inj first
    · split at first <;> cases Library.ok_inj first

private theorem source_for_error4_loop_sends (reads : IpAdmissionReads mem host view)
    {source destination picked : U32} {slice : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (picks : U32 → Prop) (ours : picks destination)
    (place : ∀ address, view.holds4 address = true → picks address) :
    ∀ (fuel : Nat) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      v4.source_for_error4_loop mem host.config host.v4 host.v4_len
        host.v6 host.v6_len host.last4 host.last6 host.limit host.limit4
        host.icmp host.payload_max host.routes4_len host.routes6_len host.now
        host.last4_until host.last6_until host.routes4 host.routes6
        host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos
        host.redirect4_set host.redirect4_gw host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.pmtu6 host.path_mtu_entries host.has_pmtu4
        host.has_pmtu6 host.ident4 host.ident4_wake host.link_mtu6 host.six
        host.acquiring4 host.pmtu4 host.address_limits host.route_limits destination source
        slice cursor = ok picked →
      picks picked := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [v4.source_for_error4_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      dsimp only at run
      split at run
      · rw [← Library.ok_inj run]; exact place _ (reads.holds4_of_place read active found)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        exact ih _ (Nat.lt_of_lt_of_le (cursor_step active stepped) enough) next (Nat.le_refl _) run
    · rw [← Library.ok_inj run]; exact ours

/-- The source of an IPv4 Time Exceeded is the destination or an address held. -/
theorem IpAdmissionReads.source_for_error4_picks (reads : IpAdmissionReads mem host view)
    {source destination picked : U32}
    (run : v4.source_for_error4 mem host destination source = ok picked) :
    picked = destination ∨ view.holds4 picked = true := by
  unfold v4.source_for_error4 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · exact .inl (Library.ok_inj run).symm
  · obtain ⟨slice, read, run⟩ := Library.bind_ok_inv run
    exact source_for_error4_loop_sends reads read
      (fun address => address = destination ∨ view.holds4 address = true) (.inl rfl)
      (fun _ held => .inr held) _ 0#usize (Nat.le_refl _) run

#print axioms IpAdmissionReads.sends4_of_ours
#print axioms IpAdmissionReads.source_for_error4_picks

end StackGlue.Poll
