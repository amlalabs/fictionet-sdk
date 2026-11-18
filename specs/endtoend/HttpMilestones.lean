import HttpHistory

namespace EndToEnd.Http

private inductive Milestone where
  | ingress (frames : List Bytes)
  | network (event : NetworkSpec.VisibleEntry)
  | frame (ep : Side) (b : Bytes)
  | packet (ep : Side) (b : Bytes) (d : IpSpec.Delivery)
  | segment (ep : Side) (src dst : TcpSpec.Address) (arrival : TcpSpec.Arrival) (ch : TcpSpec.Choice)
  | read (ep : Side) (id : Nat) (b : ByteStream.Service.Range)
  | stream (ep : Side) (id : Nat) (i : ByteStream.Service.Input) (o : ByteStream.Service.Output)
  | http (ep : Side) (id : Nat) (i : HttpSpec.Input) (o : HttpSpec.Observation)
  deriving DecidableEq

private def Milestone.call : Milestone → Call
  | .ingress bs => .ingress bs
  | .network e => .network e
  | .frame ep b => .receiveFrame ep b
  | .packet ep b d => .ip ep (.packet4 b .unicast) [.deliver d] []
  | .segment ep a b arrival ch => .tcp ep (.receive ⟨a,b,arrival⟩ ch)
  | .read ep n b => .tcp ep (.read (some (n,.data b)))
  | .stream ep n i o => .stream ep n i o
  | .http ep n i o => .http ep n i o

private def milestone (c : Call) : Option {m : Milestone // m.call = c} := match c with
  | .ingress bs => some ⟨.ingress bs, rfl⟩
  | .network e => some ⟨.network e, rfl⟩
  | .receiveFrame ep b => some ⟨.frame ep b, rfl⟩
  | .ip ep (.packet4 b .unicast) [.deliver d] [] => some ⟨.packet ep b d, rfl⟩
  | .tcp ep (.receive ⟨a,b,arrival⟩ ch) => some ⟨.segment ep a b arrival ch, rfl⟩
  | .tcp ep (.read (some (n,.data b))) => some ⟨.read ep n b, rfl⟩
  | .stream ep n i o => some ⟨.stream ep n i o, rfl⟩
  | .http ep n i o => some ⟨.http ep n i o, rfl⟩
  | _ => none

private def sameMilestone (a b : Call) := match milestone a, milestone b with
  | some x, some y => decide (x.val = y.val)
  | _, _ => false

private theorem same_call {a b : Call} (eq : sameMilestone a b = true) : a = b := by
  unfold sameMilestone at eq
  split at eq
  · rename_i x y _ _
    exact x.property.symm.trans ((congrArg Milestone.call (of_decide_eq_true eq)).trans y.property)
  · contradiction

/-- Compare the finite visible milestones while skipping unrelated calls,
    including TCP steps whose full host states contain functions. -/
def orderedMilestones : List Call → List Call → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: remaining, b :: bs => if sameMilestone a b then orderedMilestones remaining bs
                         else orderedMilestones (a :: remaining) bs

theorem orderedMilestones_sound {need seen} (ok : orderedMilestones need seen = true) :
    need.Sublist seen := by
  induction seen generalizing need with
  | nil => cases need <;> simp_all [orderedMilestones]
  | cons b bs ih =>
    cases need with
    | nil => exact List.nil_sublist _
    | cons a remaining =>
      simp only [orderedMilestones] at ok
      split at ok
      · rename_i eq
        obtain rfl := same_call eq
        exact .cons_cons _ (ih ok)
      · exact .cons _ (ih ok)

end EndToEnd.Http
