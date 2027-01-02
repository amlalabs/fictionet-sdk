import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.IpHeld
import StackProofs.Top.Glue.Ingress
import StackProofs.Top.Glue.PollEntryPrefixArrive

/-! # `Stack.deliver_frame` at the socket tables, read at the two transport hosts

The socket tables and the two transport hosts are told the same things in the same
order, so a delivery at the tables is the same delivery at the hosts. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open StackDriven.Prepare (linkTold ipTakes ipLayer ipLearns transportsTakes transportsLearns networkTakes networkTold)

section Natural

variable {im : IpMemory} {U V : Type} {above : Upper U} {hosts : Upper V} {f : U → V} {now : U64}

/-- What the layers read of `U` is in `f u`, and their calls at the time `now` keep it so. -/
structure UpperRead (above : Upper U) (hosts : Upper V) (f : U → V) (now : U64) : Prop where
  arrive : ∀ {u u' record refusal}, above.arrive u now record = ok (refusal, u') →
    hosts.arrive (f u) now record = ok (refusal, f u')
  unblocked : ∀ {u u'}, above.unblocked u = ok u' → hosts.unblocked (f u) = ok (f u')
  taken : ∀ {u u' lesson}, above.too_big_taken u = ok (lesson, u') → hosts.too_big_taken (f u) = ok (lesson, f u')

theorem UpperRead.error_taken (read : UpperRead above hosts f now) {ip ip' : StackDriven.IpState im} {u u' : U}
    (run : error_taken above im.mem ip u now = ok (ip', u')) : error_taken hosts im.mem ip (f u) now = ok (ip', f u') := by
  unfold fictionet_stack.error_taken at run ⊢
  obtain ⟨⟨lesson, next⟩, taken, run⟩ := Library.bind_ok_inv run
  rw [read.taken taken, Std.bind_ok]
  cases lesson with
  | none => obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; rfl
  | some report =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    simp only [Std.uncurry_apply_pair, told, Std.bind_ok]

theorem UpperRead.deliver_ip_held (read : UpperRead above hosts f now) {ip ip' : StackDriven.IpState im} {u u' : U}
    (run : deliver_ip_held above im.mem ip u now = ok (ip', u')) :
    deliver_ip_held hosts im.mem ip (f u) now = ok (ip', f u') := by
  unfold fictionet_stack.deliver_ip_held at run ⊢
  obtain ⟨held, heldRun, run⟩ := Library.bind_ok_inv run
  rw [heldRun, Std.bind_ok]
  obtain ⟨⟨next, refused⟩, handed, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, released, taught⟩ := Library.bind_ok_inv run
  cases held with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handed
    simp only [Std.bind_ok, Std.uncurry_apply_pair, released, read.error_taken taught]
  | some record =>
    obtain ⟨⟨refusal, mid⟩, arrived, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨answer, answered, handed⟩ := Library.bind_ok_inv handed
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handed
    cases refusal with
    | none =>
      obtain rfl := Library.ok_inj answered
      simp only [read.arrive arrived, Std.bind_ok, Std.uncurry_apply_pair, released, read.error_taken taught]
    | some why =>
      obtain ⟨_, given, same_⟩ := Library.bind_ok_inv answered
      obtain rfl := Library.ok_inj same_
      simp only [read.arrive arrived, given, Std.bind_ok, Std.uncurry_apply_pair, released, read.error_taken taught]

theorem UpperRead.deliver_ip_packet (read : UpperRead above hosts f now) {ip ip' : StackDriven.IpState im} {u u' : U}
    {packet refusal} (run : deliver_ip_packet above im.mem ip u now packet = ok (refusal, ip', u')) :
    deliver_ip_packet hosts im.mem ip (f u) now packet = ok (refusal, ip', f u') := by
  unfold fictionet_stack.deliver_ip_packet at run ⊢
  obtain ⟨told, first, run⟩ := StackEffect.RouteTold.of_run run
  refine ((first.read read.unblocked).goes_on _).trans ?_
  obtain ⟨⟨answer, ip₁⟩, arrived, run⟩ := Library.bind_ok_inv run
  rw [arrived, Std.bind_ok]
  cases answer with
  | Done =>
    obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    simp only [Std.uncurry_apply_pair, read.unblocked told, Std.bind_ok]
  | Refused why => cases Library.ok_inj run; rfl
  | Held =>
    obtain ⟨⟨_, _⟩, held, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    simp only [Std.uncurry_apply_pair, read.deliver_ip_held held, Std.bind_ok]
  | Up record =>
    obtain ⟨isError, kind, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨why, next⟩, handed, run⟩ := Library.bind_ok_inv run
    obtain ⟨ip₂, answered, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run ⊢
    simp only [kind, read.arrive handed, answered, Std.bind_ok, Std.uncurry_apply_pair]
    cases isError with
    | false => cases Library.ok_inj run; rfl
    | true =>
      obtain ⟨⟨_, _⟩, taught, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      simp only [↓reduceIte, read.error_taken taught, Std.bind_ok, Std.uncurry_apply_pair]

theorem UpperRead.deliver_frame {s s' : stackOn! lm im} (read : UpperRead above hosts f s.last_now) {u u' : U} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem above s u frame = ok (s', u')) :
    Stack.deliver_frame lm.mem im.mem hosts s (f u) frame = ok (s', f u') := by
  unfold Stack.deliver_frame at run ⊢
  obtain ⟨⟨answer, link⟩, arrived, run⟩ := Library.bind_ok_inv run
  rw [arrived, Std.bind_ok]
  obtain ⟨⟨mid, next⟩, went, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, due, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  simp only [Std.uncurry_apply_pair] at went ⊢
  suffices same : _ = ok (mid, f next) from (congrArg (Std.bind · _) same).trans (by
    simp only [Std.bind_ok, Std.uncurry_apply_pair, due])
  cases answer with
  | Done =>
    unfold Stack.link_took at went ⊢
    obtain ⟨_, ipRun, went⟩ := Library.bind_ok_inv went
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    simp only [ipRun, read.unblocked told, Std.bind_ok]
  | Refused why => cases Library.ok_inj went; rfl
  | Held =>
    obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
    cases Library.ok_inj went
    simp only [read.unblocked told, Std.bind_ok]
  | Up packet =>
    obtain ⟨⟨refusal, _, _⟩, handed, went⟩ := Library.bind_ok_inv went
    simp only [read.deliver_ip_packet handed, Std.bind_ok, Std.uncurry_apply_pair] at went ⊢
    cases refusal with
    | none => cases Library.ok_inj went; rfl
    | some why =>
      unfold Stack.ip_refused at went ⊢
      obtain ⟨_, linkRun, went⟩ := Library.bind_ok_inv went
      obtain ⟨_, told, went⟩ := Library.bind_ok_inv went
      cases Library.ok_inj went
      simp only [linkRun, read.unblocked told, Std.bind_ok]

end Natural

variable {im : IpMemory} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "PTcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "PUdp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "Hosts" => hosts PTcp PUdp

/-- The socket tables hear what their two hosts hear. -/
theorem socket_hosts_read (entries : Machines.Storage.SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) (s : ifaceOn! lm im) (control : Control) :
    UpperRead (socketUpper tcp udp) Hosts (socketTransports : Socks → _) s.stack.last_now where
  arrive := by
    intro u u' record refusal run
    have pair := (socket_dispatch_of_entries tcp udp (s := s) (ss := u) (control := control) entries).arriveEq record
    exact (StackGlue.transport_arrive_eq PTcp PUdp (socketTransports u) control.turn control.chosen control.holder s.stack.last_now
      record).trans (pair.symm.trans ((congrArg (Std.bind · _) run).trans (Std.bind_ok _ _)))
  unblocked := by
    intro u u' run
    have pair := (socket_dispatch_of_entries tcp udp (s := s) (ss := u) (control := control) entries).unblockedEq
    exact (StackGlue.transport_unblocked_eq PTcp PUdp (socketTransports u) control.turn control.chosen control.holder).trans
      (pair.symm.trans ((congrArg (Std.bind · _) run).trans (Std.bind_ok _ _)))
  taken := by
    intro u u' lesson run
    have pair := (socket_dispatch_of_entries tcp udp (s := s) (ss := u) (control := control) entries).tooBigEq u
      control.holder
    exact (StackGlue.transport_too_big_taken_eq PTcp PUdp (socketTransports u) control.turn control.chosen control.holder).trans
      (pair.symm.trans ((congrArg (Std.bind · _) run).trans (Std.bind_ok _ _)))

#print axioms UpperRead.deliver_frame
#print axioms socket_hosts_read

end StackGlue.Poll
