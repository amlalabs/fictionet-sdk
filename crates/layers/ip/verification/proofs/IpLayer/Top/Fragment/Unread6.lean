import IpLayer.Lemmas.V6.Arrive.Arrived6
import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Fragment.FullTable
import IpLayer.Top.Routed.Arrival6

/-! # The IPv6 fragments that `v6.gather` drops unread

One without data, one whose Fragment header starts past octet 128, and one whose data ends past a slot. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false
open scoped Classical

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- A host whose link has an MTU below 1280 octets has no IPv6 address and takes none in, so what it accepts is to a
group. -/
theorem RoutedAt.small_link (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    {p : List UInt8} {destination : U128} (to_ : destination6 p = natBytes 16 destination.val)
    (small : h.config.mtu.val < 1280) (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) p) :
    multicast6 (destination6 p) = true := by
  have none_ : h.addresses6.held = [] := by
    by_contra some_
    have least := at_.inv.cfgOk.mtu_ge
    rw [ite_eq_right some_] at least
    omega
  have untaken : (st.takenFor6 c₀ now p).v6 = none := by
    rw [at_.taken6 clock to_]
    cases named : TakenAddress.v6 _ with
    | none => rfl
    | some d =>
      have takes := (IpAdmissionView.taken_v6 named).2.1
      simp [IpAdmissionView.takes6, Option.any_eq_true, IpAdmissionView.holds6, hostView, none_] at takes
  have ours := addressed.2.1
  simp only [hostConfigTaking, TakenAddress.names6, untaken, hostOf_own6, none_, List.any_nil, Option.any_none, Bool.false_or,
    Bool.and_eq_true] at ours
  exact ours.1

variable {p : Slice U8} {header : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {f : fictionet_proto_ip.ipv6.Fragment}
  {start from_ : Usize} {data : Slice U8}

/-- Each has its reason. -/
private theorem RoutedAt.unread_reason (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    {destination : U128} (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val))
    (props : DecodeFragmentProps h.config h.addresses4 h.addresses6 h.groups4 h.groups6 p header at_f)
    (piece : Piece6 p header at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length)
    {q : Whole.State} (room : q.reassembly_data4 = st.q.reassembly_data4) :
    Silent6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) q (wire p.val) ∨
      SmallSlot6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) q (wire p.val) := by
  have walk : walked (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val) =
      .fragment at_f.val header.field.val := by rw [walked, walkFrom_taking]; exact props.walk_eq
  have queueable := queueable_taking (taken := st.takenFor6 c₀ now (wire p.val)).mpr props.queueable
  have holds : room6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) q =
      min s.reasm.data_max.val 65535 := by
    rw [room6, room, at_.inv.reassemblyData4]; rfl
  have silent := fun drop => Or.inl (b := SmallSlot6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) q (wire p.val))
    (.inr (.inr ⟨at_f.val, header.field.val, walk, queueable, drop⟩) :
      Silent6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) q (wire p.val))
  rcases why with none_ | far | long
  · exact silent (.inl (by rw [piece.bytes]; exact List.eq_nil_of_length_eq_zero ((wire_length _).trans none_)))
  · exact silent (.inr (.inl far))
  replace long := (min_le_left _ 65535).trans_lt long
  rw [← piece.finish, ← holds] at long
  by_cases runs : 1280 ≤ h.config.mtu.val
  · have := at_.inv.dataRoom.2 runs
    exact silent (.inr (.inr (.inl ⟨long, by omega⟩)))
  · exact .inr ⟨Nat.lt_of_not_le runs, at_.small_link clock to_ (Nat.lt_of_not_le runs) addressed, _, _, walk, queueable,
      long⟩

/-- **`v6.gather` drops such a fragment**, and nothing of the host changes. -/
theorem RoutedAt.gather_unread (at_ : RoutedAt mem c₀ h s st) (clock : h.routes6 = [] ∨ s.host.now = now)
    (cast : fictionet_interface_packets.LinkCast) {destination : U128}
    (to_ : destination6 (wire p.val) = natBytes 16 destination.val)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now (wire p.val))) (wire p.val))
    (props : DecodeFragmentProps h.config h.addresses4 h.addresses6 h.groups4 h.groups6 p header at_f)
    (reads : GatherReads p header at_f f start from_ data) (piece : Piece6 p header at_f f start from_ data)
    (why : data.length = 0 ∨ 128 < at_f.val ∨ s.reasm.data_max.val < start.val + data.length) :
    Gathers6 mem c₀ h now s st cast p header at_f := by
  obtain ⟨before, st0, first, quiet, still, drop, left, same, routes, six, -⟩ :=
    at_.recv6 clock (cast != .Unicast) to_
      (fun _ _ => recv6_silent
        (fun _ _ accepted => by have := accepted.2.2; rw [walkFrom_taking, props.walk_eq] at this; cases this)
        fun position fragment => by
          obtain ⟨_, walk⟩ := fragment.2.2.1
          rw [walkFrom_taking, props.walk_eq] at walk
          cases walk
          exact fragDrop6_of_read (c := h.config) (e4 := h.addresses4) (e6 := h.addresses6) (g4 := h.groups4)
            (g6 := h.groups6) props.at_ge_40 at_.inv.dataRoom.2 piece.start_eq
            ((congrArg List.length piece.bytes).trans (wire_length data.val)) why)
      fun _ later => at_.unread_reason clock to_ addressed props piece why (by rw [later])
  refine ⟨.Done, s, _, st0, v6_gather_dropped now reads why, .dropped first quiet rfl drop left, same, routes, six,
    rfl, still.imp (fun none_ => ⟨rfl, fun e inside => ?_⟩) id⟩
  obtain ⟨rfl, -⟩ := none_
  rw [List.mem_singleton.mp inside, (routedEv_shows _ _ _ _).2.2.2.2]
  rfl

end IpLayerTop
