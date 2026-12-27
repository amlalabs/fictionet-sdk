import IpLayer.Inv.Owes
import IpLayer.Lemmas.Id4.HostIds

/-! # A datagram sent draws from the counters of the host

`wrap` sends an IPv4 datagram with DF set and leaves the counters, or draws its Identification (`idsStep_send4`). It is
told of the messages that wait (`waiting_told`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerId4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The queue of messages owed shows whether one waits. -/
theorem waiting_told {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {icmp : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owed : List StackBoundary.Frame} (owes : Owes mem icmp owed)
    (some_ : owed ≠ []) : decide (icmp.len > 0#usize) = true := by
  have := owes.frames_len
  have := List.length_pos_iff.mpr some_
  exact decide_eq_true (by scalar_tac)

/-- The datagram `d` is sent: it has DF set and draws nothing, or its Identification is the one `take` gave. -/
theorem idsStep_send4 {c : Config} {host host' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State}
    {clockMs mdl : Nat} {req : Send} {r : Ipv4SendResult} {frames : List StackBoundary.Frame}
    {u : StackBoundary.SendResult}
    {d : Ipv4Datagram} {tuple : id4.Tuple} {df waiting : Bool} {id : U16} (later : host.now.val ≤ host'.now.val)
    (early : host'.now.val < U64.max) (keyed : host.ident4.key = EndpointsProofs.foldKey c.ipv4_id_key)
    (added : q'.sent4 = q.sent4 ++ [(host'.now.val, mdl, d)]) (alive : 0 < mdl) (told : q.owed ≠ [] → waiting = true)
    (dont : d.header.df = df) (atomic : df = true → Ipv4Atomic d)
    (key : Ipv4IdKey d = (tuple.source.val, tuple.destination.val, tuple.protocol.val))
    (read : d.header.identification.toNat = id.val)
    (selected : (df = true ∧ host'.ident4 = host.ident4) ∨ (df = false ∧ ∃ lifetime : U64, lifetime.val = mdl ∧
      Issue host.ident4 host'.ident4 tuple host'.now lifetime waiting id)) :
    host'.ident4.key = host.ident4.key ∧
      IdsStep c q (hostIds host) (.send4 host'.now.val clockMs req r frames u) q' (hostIds host') := by
  have added : q'.sent4.drop q.sent4.length = [(host'.now.val, mdl, d)] := by rw [added, List.drop_left]
  rcases selected with ⟨set, same⟩ | ⟨clear, lifetime, rfl, issue⟩
  · have none_ := atomic set
    have idle := hostIds_idle same later
    exact ⟨congrArg (·.key) same, later, idle.left, .inr ⟨mdl, d, added, alive, fun na => absurd none_ na,
      ⟨fun _ => idle.counters, fun na => absurd none_ na, fun na => absurd none_ na, fun na => absurd none_ na,
        fun _ => by rw [idle.counters], fun na => absurd none_ na⟩, fun na => absurd none_ na⟩⟩
  · have nonAtomic : ¬ Ipv4Atomic d := fun atomic => Bool.noConfusion (atomic.1.symm.trans (dont.trans clear))
    refine ⟨issue.key, later, issue.left, .inr ⟨_, d, added, alive, fun _ => early,
      issue.drawn keyed key read alive nonAtomic told, fun _ => ?_⟩⟩
    rw [counterOf_eq keyed key, hostIds, issue.held]
    exact Nat.le_max_right _ _

end IpLayerId4
