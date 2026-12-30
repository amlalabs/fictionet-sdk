import FictionetLayerIp.Groups.Host_next_hop6
import FictionetLayerIp.Groups.Host_next_hop6_at_loop
import Library

/-! # The next hop of an IPv6 packet is an IPv6 address

Whatever the memory gives and whatever routes are installed. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerHost

/-- If `run` returns an address, it is an IPv6 one. -/
private def Six (run : Result (Option Address)) : Prop :=
  ∀ hop, run = ok (some hop) → ∃ next : U128, hop = .V6 (core.num.U128.to_be_bytes next)

private theorem six_none : Six (ok none) := fun _ run => by cases Library.ok_inj run

private theorem six_some (x : U128) : Six (do let a ← Address.v6 x; ok (some a)) := fun hop run => by
  unfold Address.v6 at run
  simp only [lift, bind_ok, ok.injEq, Option.some.injEq] at run
  exact ⟨_, run.symm⟩

private theorem six_bind {α : Type} {first : Result α} {next : α → Result (Option Address)}
    (six : ∀ x, first = ok x → Six (next x)) : Six (do let x ← first; next x) := fun hop run => by
  obtain ⟨x, ran, run⟩ := Library.bind_ok_inv run
  exact six x ran hop run

private theorem six_ite {c : Prop} [Decidable c] {a b : Result (Option Address)} (yes : c → Six a) (no : ¬c → Six b) :
    Six (if c then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)

private theorem six_loop (c : Config) (held routes first : Usize) (t : R6) (destination : U128) (now : U64)
    (addresses : Slice Cidr6) (i : Usize) :
    Six (Host.next_hop6_at_loop mem c held routes first t destination now addresses i) := by
  have default_ : Six (if c.gateway6 = 0#u128 then ok none else do let a ← Address.v6 c.gateway6; ok (some a)) :=
    six_ite (fun _ => six_none) fun _ => six_some _
  rw [Host.next_hop6_at_loop]
  refine six_ite (fun more => ?_) fun _ => six_ite (fun _ => ?_) fun _ => default_
  · refine six_bind fun _ _ => six_bind fun _ _ => six_bind fun _ _ => six_bind fun _ _ =>
      six_ite (fun _ => six_some _) fun _ => six_bind fun next step => ?_
    have : next.val = i.val + 1 := by
      obtain ⟨_, ran, value⟩ := Library.ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      cases Library.ok_inj (ran.symm.trans step)
      exact value
    exact six_loop c held routes first t destination now addresses next
  · refine six_bind fun _ _ => six_bind fun chosen _ => ?_
    cases chosen with
    | none => exact default_
    | some gateway => exact six_some gateway
termination_by held.val - i.val
decreasing_by scalar_tac

theorem next_hop6_at_family (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (destination : U128) (now : U64) (hop : Address)
    (run : Host.next_hop6_at mem h destination now = ok (some hop)) :
    ∃ next : U128, hop = .V6 (core.num.U128.to_be_bytes next) := by
  revert hop
  unfold Host.next_hop6_at
  exact six_bind fun _ _ => six_ite (fun _ => six_some _) fun _ => six_bind fun _ _ => six_ite (fun _ => six_some _) fun _ =>
    six_bind fun _ _ => six_ite (fun _ => six_some _) fun _ => six_bind fun _ _ => six_loop mem _ _ _ _ _ _ _ _ _

theorem next_hop6_family {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {destination : U128} {hop : Option Address}
    (run : Host.next_hop6 mem h destination = ok hop) :
    ∃ next : Option U128, Host.next_hop6 mem h destination = ok (next.map fun y => .V6 (core.num.U128.to_be_bytes y)) := by
  cases hop with
  | none => exact ⟨none, run⟩
  | some hop =>
    obtain ⟨next, rfl⟩ := next_hop6_at_family mem h destination h.now hop run
    exact ⟨some next, run⟩

end IpLayerHost
