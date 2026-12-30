import StackProofs.Top.Glue.FirstOwedInside
import StackProofs.Top.Glue.OwedShrinks
import StackProofs.Top.Glue.TurnsBackKept

/-! # Nothing that IP owes is for the host itself

At the head of a phase of egress the stack takes in what IP owes the host itself. From then on nothing owed is for the host but the
rest of a datagram that has begun to leave on the link, and no reassembly is due: a send on the link brings no message
(`InsideSettled.kept`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerQueue IpLayerTop IpLayerWire
open FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

variable {im : IpMemory}

/-- The packet `f` leaves the host. -/
def Leaves (s : stackOn! lm im) (f : StackBoundary.Frame) : Prop :=
  ∃ to_, addrOf to_ = (frameKey f).destination ∧ tx.Stack.turns_back lm.mem im.mem s to_ = ok false

/-- No reassembly is due, and every message that IP owes and that has not begun to leave leaves the host. -/
def InsideSettled (s : stackOn! lm im) : Prop :=
  ∃ frames, OwesAt s.last_now frames s.ip ∧ ∀ f ∈ frames.dropWhile laterFragment, Leaves s f

/-- When the search finds no message for the host itself, every message that has not begun to leave leaves it. -/
theorem owed_leaves {s : stackOn! lm im} {owed : List StackBoundary.Frame} (owes : Owes (ipMem im) s.ip.host.icmp owed)
    (half : s.ip.host.icmp.count.val + s.ip.host.icmp.count.val ≤ Usize.max)
    (none_ : tx.Stack.first_owed_inside lm.mem im.mem s = ok s.ip.host.icmp.len) :
    ∀ f ∈ owed.dropWhile laterFragment, Leaves s f := by
  refine owed_destinations owes (P := fun aim => ∃ to_, addrOf to_ = aim ∧ tx.Stack.turns_back lm.mem im.mem s to_ = ok false) ?_
  suffices search : ∀ left (i : Usize), s.ip.host.icmp.len.val - i.val = left →
      tx.Stack.first_owed_inside_loop lm.mem im.mem s i = ok s.ip.host.icmp.len → ∀ j, i.val ≤ j → j < s.ip.host.icmp.len.val →
        ∀ f, MessageAt (ipMem im) s.ip.host.icmp j f false → Leaves s f from
    fun j => search _ 0#usize rfl none_ j (Nat.zero_le _)
  intro left
  induction left with
  | zero => intro i none_ _ j _ _; omega
  | succ left ih =>
    intro i more run j from_ below f message
    have inside : i < s.ip.host.icmp.len := by scalar_tac
    rw [tx.Stack.first_owed_inside_loop, ite_eq_left inside] at run
    obtain ⟨yes, asked, run⟩ := Library.bind_ok_inv run
    cases yes with
    | true => cases Library.ok_inj run; exact absurd inside (lt_irrefl _)
    | false =>
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, add', value⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (add.symm.trans add')
      have one : next.val = i.val + 1 := value
      obtain rfl | later : i.val = j ∨ next.val ≤ j := by omega
      · obtain ⟨bytes, read, same, -⟩ := message.bytes_run half
        obtain ⟨to_, found, is⟩ := packet_destination same message.version
        exact ⟨to_, is, by simpa [tx.Stack.owed_inside, message.begun_run half, read, found] using asked⟩
      · exact ih next (by omega) run j later below f message

variable {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4} {g4 : List U32}
  {g6 : List U128} {six₀ : StartSix} {ctor : State → Prop} {a b : stackOn! lm im}

/-- What stands behind the rest of a begun datagram stood there before when the queue got shorter from its front. -/
private theorem behind_rest {left frames : List StackBoundary.Frame} (fewer : left <:+ frames) :
    left.dropWhile laterFragment ⊆ frames.dropWhile laterFragment := by
  obtain ⟨gone, rfl⟩ := fewer
  rw [List.dropWhile_append]
  split
  · exact List.Subset.refl _
  · exact fun _ inside => List.mem_append_right _ ((List.dropWhile_sublist _).subset inside)

/-- What the settle leaves. -/
theorem InsideSettled.of_first {l h} (at_ : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h)
    (clock : a.ip.host.now = a.last_now) (later : a.last_now.val < a.ip.reasm.earliest.val)
    (none_ : tx.Stack.first_owed_inside lm.mem im.mem a = ok a.ip.host.icmp.len) : InsideSettled a := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := at_
  exact ⟨_, ⟨at_.inv.owed, clock ▸ le_rfl, fun _ _ => clock ▸ rfl, at_.inv.pmax.payload6 ▸ Nat.min_le_right .., later⟩,
    owed_leaves at_.inv.owed at_.inv.icmpCountHalf none_⟩

/-- IP owes nothing. -/
theorem InsideSettled.of_empty {l h} (at_ : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h)
    (clock : a.ip.host.now.val ≤ a.last_now.val) (later : a.last_now.val < a.ip.reasm.earliest.val)
    (none_ : a.ip.host.icmp.len.val = 0) : InsideSettled a := by
  obtain ⟨_, _, _, _, _, _, at_⟩ := at_
  have empty := at_.inv.owed.nil_iff.mpr none_
  exact ⟨[], ⟨empty ▸ at_.inv.owed, clock, fun no => (no rfl).elim, at_.inv.pmax.payload6 ▸ Nat.min_le_right .., later⟩, nofun⟩

/-- **A send on the link keeps that.** -/
theorem InsideSettled.kept {l h l' h'} (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor b.ip l' h') (clock : b.last_now = a.last_now)
    (medium : b.link.medium = a.link.medium) {calls : List (IpCallAt im)} (ran : IpCallsRan calls a.ip b.ip)
    (sends : ∀ call ∈ calls, call.now = a.last_now ∧ (call.op.own ∨ call.op.asks)) (settled : InsideSettled a) : InsideSettled
        b := by
  obtain ⟨frames, at_, leaves⟩ := settled
  obtain ⟨left, fewer, now_, same⟩ := at_.calls ran sends
  refine ⟨left, clock ▸ now_, fun f here => ?_⟩
  obtain ⟨to_, is, away⟩ := leaves f (behind_rest fewer here)
  have here := (List.dropWhile_sublist _).subset here
  have old : IpRoutesNow a := ⟨at_.small, at_.routesAt (List.ne_nil_of_mem (fewer.subset here))⟩
  have new : IpRoutesNow b := by rw [IpRoutesNow, clock]; exact ⟨at_.small, now_.routesAt (List.ne_nil_of_mem here)⟩
  exact ⟨to_, is, (turns_back_kept before after old new clock (keeps_routed StackDriven.ipMem_laws same) medium to_).trans away⟩

#print axioms InsideSettled.kept

end StackGlue.Poll
