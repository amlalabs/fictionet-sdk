import StackProofs.Top.Glue.PollPublicPollJoinRxDeliver

/-! # The socket set returns where its two hosts do

What the rules say of a call to TCP and UDP, the sockets around them have too. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

namespace StackGlue.Poll

section Back

variable {im : IpMemory} {U V : Type} {above : Upper U} {hosts : Upper V} {f : U → V} {now : U64}

/-- What returns below `f` returned above it. -/
structure UpperBack (above : Upper U) (hosts : Upper V) (f : U → V) (now : U64) : Prop where
  arrive : ∀ {u v record refusal}, hosts.arrive (f u) now record = ok (refusal, v) →
    ∃ u', above.arrive u now record = ok (refusal, u') ∧ f u' = v
  unblocked : ∀ {u v}, hosts.unblocked (f u) = ok v → ∃ u', above.unblocked u = ok u' ∧ f u' = v
  taken : ∀ {u v lesson}, hosts.too_big_taken (f u) = ok (lesson, v) →
    ∃ u', above.too_big_taken u = ok (lesson, u') ∧ f u' = v

theorem UpperBack.error_taken (back : UpperBack above hosts f now) {ip ip' : StackDriven.IpState im} {u : U} {v : V}
    (run : error_taken hosts im.mem ip (f u) now = ok (ip', v)) : ∃ u', error_taken above im.mem ip u now = ok (ip', u') ∧ f u' =
        v := by
  unfold fictionet_stack.error_taken at run ⊢
  obtain ⟨⟨lesson, _⟩, taken, run⟩ := Library.bind_ok_inv run
  obtain ⟨u', own, rfl⟩ := back.taken taken
  rw [own, Std.bind_ok]
  cases lesson with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨u', rfl, rfl⟩
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨u', by simp only [Std.uncurry_apply_pair, told, Std.bind_ok], rfl⟩

end Back

variable {p : PublicProfile}

/-- The socket set hears what its two hosts hear, and returns when they do. -/
theorem sockets_back (s : p.Iface) (control : Control) :
    UpperBack (socketUpper p.tcp p.udp) (hosts
      p.tcp.fictionet_layer_tcpmemoryMemoryInst p.udp.fictionet_layer_udpmemoryMemoryInst)
      (socketTransports : p.Sockets → _) s.stack.last_now where
  arrive := by
    intro u v record refusal run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).arriveEq
        record
    have hosts := (StackGlue.transport_arrive_eq _ _ (socketTransports u) control.turn control.chosen control.holder s.stack.last_now
      record).symm.trans run
    obtain ⟨⟨refusal', u'⟩, own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact ⟨u', own, rfl⟩
  unblocked := by
    intro u v run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).unblockedEq
    have hosts := (StackGlue.transport_unblocked_eq _ _ (socketTransports u) control.turn control.chosen control.holder).symm.trans run
    obtain ⟨u', own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    exact ⟨u', own, Library.ok_inj rest⟩
  taken := by
    intro u v lesson run
    have pair := (socket_dispatch_of_entries p.tcp p.udp (s := s) (ss := u) (control := control) p.storage.udpEntries).tooBigEq u
      control.holder
    have hosts := (StackGlue.transport_too_big_taken_eq _ _ (socketTransports u) control.turn control.chosen control.holder).symm.trans run
    obtain ⟨⟨lesson', u'⟩, own, rest⟩ := Library.bind_ok_inv (pair.trans hosts)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj rest
    exact ⟨u', own, rfl⟩

end StackGlue.Poll
