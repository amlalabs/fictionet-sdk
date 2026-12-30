import IpLayer.Top.Runs.NotTcp

/-! # A TCP segment inside the host is no message of IP's own

IP owes messages of its own only, and none of them is one of TCP. So a segment that the host sends itself goes by a SEND
(`tcp_not_owed`). It is said of a host that holds no IPv6 address and takes in none by its routes: only there does IPv4's protocol
octet decide alone. -/

open Aeneas.Std
open fictionet_layer_ip IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {now time : Nat} {taken : TakenAddress} {f : StackBoundary.Frame}

/-- Such a host takes in only what is for an IPv4 address it was given. -/
theorem IpEvolvedState.ToSelf.held {address : List UInt8} (self : st.ToSelf c₀ now address) (plain : st.anyIp = false)
    (none_ : st.q.six.held = []) : ∃ own ∈ st.addrs4, address = natBytes 4 own.address.val := by
  rcases self with own | own | ⟨_, -, ⟨_, -, takes, -⟩ | ⟨_, -, takes, -⟩⟩
  · obtain ⟨_, inside, is⟩ := List.any_eq_true.mp own
    obtain ⟨own, there, rfl⟩ := List.mem_map.mp inside
    exact ⟨own, there, beq_iff_eq.mp is⟩
  · obtain ⟨_, inside, -⟩ := List.any_eq_true.mp own
    exact absurd (none_ ▸ (show _ ∈ st.q.six.held from inside)) List.not_mem_nil
  · simp [IpEvolvedState.takes4, plain] at takes
  · simp [IpEvolvedState.takes6, plain] at takes

theorem IpEvolvedState.ToSelf.four {address : List UInt8} (self : st.ToSelf c₀ now address) (plain : st.anyIp = false)
    (none_ : st.q.six.held = []) : address.length = 4 :=
  have ⟨_, _, is⟩ := self.held plain none_
  is ▸ IpLayerWire.length_natBytes 4 _

/-- **What IP owed and handed to the host itself is no TCP segment.** -/
theorem tcp_not_owed (step : IpNativeRoutedStep c₀ st (.inHost now (.out time f) taken) st')
    (owed : ∀ f ∈ st.q.owed, NotTcp f.bytes)
    (plain : st.anyIp = false) (none_ : st.q.six.held = []) : v4Protocol f.bytes ≠ 6 := by
  obtain ⟨_, _, move, -⟩ := step.inside
  obtain ⟨_, self, about⟩ := step.2.2.2.1
  have short : (frameKey f).destination.length = 4 := by
    rcases about with is | ⟨is, -⟩
    · exact Option.some.inj (show some (frameKey f).destination = _ from is) ▸ self.four plain none_
    · cases is
  obtain ⟨_, _, front, -⟩ := move.step
  rcases move.each (P := fun f => Packet6 f.bytes ∨ Packet4 f.bytes ∧ v4Protocol f.bytes ≠ 6)
    (fun starts => Or.imp starts.six fun other => ⟨starts.four other.1, starts.protocol other.1 ▸ other.2⟩)
    (fun f inside => (owed f inside).imp_left And.left) f
        (List.mem_append_left _ (front.symm.subst (motive := (f ∈ ·)) (.head _))) with six | ⟨-, other⟩
  · rw [frameKey6 six.1 six.2] at short
    simp only [Whole.key6, destination6, slice, List.length_take, List.length_drop] at short
    have := six.1
    omega
  · exact other

end IpLayerTop
