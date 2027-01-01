import IpLayer.Top.Join.RoomMade

/-! # A reassembly the rules let any host drop, whatever else it holds or owes

`Droppable4` says it of the reassembly alone, so such a drop is never one for want of room
(`not_ringRefuses`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerHost IpLayerFrontFitting

set_option autoImplicit false

namespace StackGlue.Poll

/-- `q` without its reassemblies of `k`. -/
def without (q : Whole.State) (k : Key) : Whole.State :=
  { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := if q.held = some k then none else q.held }

/-- Every host that holds the IPv4 reassembly `r` of `k` may drop it. -/
def Droppable4 (k : Key) (r : Reassembly) : Prop :=
  ∀ (cfg : HostConfig) (q next : Whole.State), (k, r) ∈ q.reasm → next = without q k →
    Whole.Step cfg ipChoices q (.dropReasm4 k) next

theorem Droppable4.not_ringRefuses {cfg : HostConfig} {q : Whole.State} {k : Key} {r : Reassembly}
    (drop : Droppable4 k r) (held : (k, r) ∈ q.reasm) : ¬ RingRefuses cfg q (.dropReasm4 k) :=
  fun refused => refused ⟨_, drop _ _ _ held rfl⟩

end StackGlue.Poll
