import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PathWaits4

/-! # An IPv4 path that has a next hop

`HasHop4 s t source destination tos`: IP has a hop for the path at `t`, where the host holds the source. It is so where IP
does not refuse a transport's datagram (`HasHop4.carried`), and it lasts as `PathWaits4` does (`HasHop4.untold`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open IpLayerTop
open StackDriven.Prepare (ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

open private answers from StackProofs.Top.Glue.PathWaits4

/-- IP has a next hop for the path, where the host holds the source. -/
def HasHop4 {im : IpMemory} (s : stackOn! lm im) (t : U64) (source destination : U32) (tos : U8) : Prop :=
  ∀ view, IpReads (ipMem im) s.ip view → view.holds4 source = true →
    ∃ hop, view.nextHop4 t source destination tos = some hop

theorem HasHop4.routed {im : IpMemory} {a b : stackOn! lm im} {t : U64} {source destination : U32} {tos : U8}
    (has : HasHop4 a t source destination tos) (kept : HopsKept a.ip b.ip) : HasHop4 b t source destination tos := by
  intro view reads held
  obtain ⟨before, read⟩ := IpReads.exists StackDriven.ipMem_laws a.ip
  obtain ⟨_, after, routed⟩ := kept before read
  cases after.unique reads
  have held : before.holds4 source = true := by
    rwa [show view.toIpAdmissionView = _ from routed] at held
  exact (has before read held).imp fun _ route => (routed.next_hop4 held _ _ _).trans route

theorem HasHop4.untold {im : IpMemory} {a b : stackOn! lm im} {t : U64} {source destination : U32} {tos : U8}
    (has : HasHop4 a t source destination tos) (untold : Untold a b) : HasHop4 b t source destination tos :=
  has.routed untold.ip

variable {p : PublicProfile} {m : PublicModel p} {i : p.Iface} {source destination : U32} {tos : U8}
  {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

/-- IP does not carry a datagram without time to live. -/
theorem asks_live4 (at_ : LowerAt m (unlimitedStack i.stack)) {octets} (to_ : request.destination = .V4 octets) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip)) (takes : answer ≠ .Never .Arguments) :
    request.hop_limit ≠ some 0#u8 := by
  obtain ⟨_, carries⟩ := at_.ip_carries request
  obtain ⟨rfl, -⟩ := Library.ok_pair_inj (carries.header.symm.trans ran)
  exact header_lives to_ carries.decides takes

/-- **A path with a hop.** IP does not refuse the datagram. -/
theorem HasHop4.carried (at_ : LowerAt m (unlimitedStack i.stack)) (routes : IpRoutesNow i.stack)
    (asks : AsksPath4 source destination tos request) {answer ip}
    (ran : (ipTakes p.ip).LayerInst.header i.stack.ip request = ok (answer, ip)) (takes : ∀ why, answer ≠ .Never why) :
    HasHop4 i.stack i.stack.last_now source destination tos := by
  intro view reads held
  have answers := answers at_ routes asks ran reads held (.inl (takes _))
  cases answer with
  | Now => exact answers.imp fun _ => And.left
  | Later => exact answers.elim
  | Never why => exact absurd rfl (takes why)

#print axioms HasHop4.untold
#print axioms HasHop4.carried

end StackGlue.Poll
