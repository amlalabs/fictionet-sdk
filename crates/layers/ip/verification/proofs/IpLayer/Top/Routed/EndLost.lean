import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.Reassemble.EndSlot
import IpLayer.Top.Routed.Event6

/-! # The end of a reassembly whose Time Exceeded the memory refused

`EndLost`: the reassembly ends as at every deadline, and the message it owes is lost. The host is one between two calls again
(`EndLost.routed_inv`, `EndLost.ip_inv`), and the end is one loss of the rules (`EndLost.loses`, `EndLost.routed_step`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerReassemble IpLayerSend IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}

/-- The host, asked for room before it has let the message go, lost at `now` the Time Exceeded about the first fragment `z` of the
reassembly `r` of `k`, which was due. -/
structure TimeoutLost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (k : Host.Key) (r : Host.Reassembly) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (no : Machines.Storage.Refusal)
    (z : Zero) : Prop where
  first : r.zero = some z
  live : r.abandoned = false
  lost : ∃ len ≤ z.invoking.length + 48, ∃ ring, MessageLost mem cfg host q now now.val true len h1 no ring q []
  due : EndDue cfg r4 r6 q now.val k z

/-- What `Ip::end_slot` leaves of the slot `atIdx`, whose reassembly is `r`, when the memory refused by `no` the octets of the Time
Exceeded: the host `h1` and the table `r1`. -/
structure EndLost (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg tableCfg : HostConfig) (r4 : List routes.Route4)
    (r6 : List routes.Route6) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (atIdx : Usize) (eff : U64)
    (ss : Slice reasm.Slot) (hvl : atIdx.val < ss.val.length) (r : Host.Reassembly)
    (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (no : Machines.Storage.Refusal) (z : Zero) : Prop
    extends FreedSlot mem tableCfg s.reasm q.reasm atIdx ss hvl r1,
      TimeoutLost mem cfg r4 r6 { s.host with now := eff } q eff (keyOf (ss.val[atIdx.val]'hvl).key) r h1 no z where
  run : Ip.end_slot mem s atIdx eff = ok { s with host := h1, reasm := r1 }

/-- The reassembly `k` ends and `no` is on record. -/
def endLost (q : Whole.State) (k : Host.Key) (no : Machines.Storage.Refusal) : Whole.State :=
  { q with reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)), refused := q.refused ++ [no] }

variable {tableCfg : HostConfig} {atIdx : Usize} {eff : U64} {ss : Slice reasm.Slot} {hvl : atIdx.val < ss.val.length}
  {r : Host.Reassembly} {h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {no : Machines.Storage.Refusal} {z : Zero}

theorem EndLost.routed_inv (ended : EndLost mem (hostOf c e4 e6 g4 g6) tableCfg r4 r6 s q atIdx eff ss hvl r h1 r1 no z)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (later : s.host.now.val ≤ eff.val) (small : eff.val < U64.max) :
    RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := h1, reasm := r1 }
      (endLost q (keyOf (ss.val[atIdx.val]'hvl).key) no) :=
  have ⟨_, _, _, lost⟩ := ended.lost
  (lost.routed_inv (s := { s with host := { s.host with now := eff } }) (inv.withNow later small)).ending ended.table
    List.filter_sublist ended.count ended.data_max ended.holding

/-- The table holds what is left without the reassembly of a slot. -/
theorem _root_.IpLayerSend.IpInv.ending (inv : IpInv mem c e4 e6 g4 g6 s q)
    (freed : FreedSlot mem (hostOf c e4 e6 g4 g6) s.reasm q.reasm atIdx ss hvl r1) :
    IpInv mem c e4 e6 g4 g6 { s with reasm := r1 }
      { q with reasm := q.reasm.filter (fun p => decide (p.1 ≠ keyOf (ss.val[atIdx.val]'hvl).key)) } :=
  IpInvFrame.inv_frame inv [.reasmMemory, .reasmSlots, .reasmEarliest] [.reasm]
    (by ip_frame_same [freed.count, freed.data_max, freed.holding]) (by ip_frame_same) (by
      ip_frame_rest
      case reasm => exact freed.table
      case reasmV4Ok => exact fun k0 r0 member four => inv.reasmV4Ok k0 r0 (List.mem_filter.mp member).1 four
      case waits => exact Nat.le_trans (IpLayerQueue.taken_kept (q := q) (.refl _) (List.length_filter_le _ _)) inv.waits
      case sound => exact fun k0 r0 member => inv.sound k0 r0 (List.mem_filter.mp member).1
      case v4Live =>
        exact fun s0 d0 p0 i0 r0 member => inv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp member).1)

theorem EndLost.ip_inv
    (ended : EndLost mem (hostOf c e4 e6 g4 g6) (hostOf c e4 e6 g4 g6) [] [] s q atIdx eff ss hvl r h1 r1 no z)
    (inv : IpInv mem c e4 e6 g4 g6 s q) (later : s.host.now.val ≤ eff.val) (small : eff.val < U64.max) :
    IpInv mem c e4 e6 g4 g6 { s with host := h1, reasm := r1 } (endLost q (keyOf (ss.val[atIdx.val]'hvl).key) no) :=
  have ⟨_, _, _, lost⟩ := ended.lost
  (lost.ip_inv (s := { s with host := { s.host with now := eff } }) (IpLayerV4.ipInv_with_now inv eff later small)).ending ended.toFreedSlot

/-- The end of the reassembly is one loss of the rules. -/
theorem EndLost.loses {cfg wide : HostConfig} {ch : Choices}
    (ended : EndLost mem cfg tableCfg r4 r6 s q atIdx eff ss hvl r h1 r1 no z)
    (entry : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ q.reasm) (due : r.deadline ≤ eff.val)
    (unfinished : ¬ ∃ n z, Finished r n z) (held : q.held = none) :
    Whole.Loses wide ch q no (.ended eff.val (keyOf (ss.val[atIdx.val]'hvl).key))
      (endLost q (keyOf (ss.val[atIdx.val]'hvl).key) no) := by
  obtain ⟨_, short, _, lost⟩ := ended.lost
  obtain ⟨late, may⟩ := lost.late short
  exact ⟨late, ⟨r, z, entry, due, unfinished, ended.first, ended.live, may⟩, by simp [endLost, held]⟩

/-- Every entry of the reassembly in the rules is that one. -/
theorem EndLost.due_all {cfg : HostConfig} (ended : EndLost mem cfg tableCfg r4 r6 s q atIdx eff ss hvl r h1 r1 no z)
    (table : ReasmInv mem tableCfg s.reasm q.reasm) (entry : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ q.reasm) :
    ∀ r' z', (keyOf (ss.val[atIdx.val]'hvl).key, r') ∈ q.reasm → r'.zero = some z' →
      EndDue cfg r4 r6 q eff.val (keyOf (ss.val[atIdx.val]'hvl).key) z' := by
  intro r' z' other first
  have same : (keyOf (ss.val[atIdx.val]'hvl).key, r') = (keyOf (ss.val[atIdx.val]'hvl).key, r) :=
    List.inj_on_of_nodup_map (List.pairwise_map.mpr table.pairwise) other entry rfl
  cases same
  cases ended.first.symm.trans first
  exact ended.due

/-- On a host with any static routes it is one event, with its reason. -/
theorem EndLost.routed_step {c₀ : Config} {st : IpEvolvedState} (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (ended : EndLost mem (hostOf c e4 e6 g4 g6) tableCfg st.tried4 st.tried6 s st.q atIdx eff ss hvl r h1 r1 no z)
    (table : ReasmInv mem tableCfg s.reasm st.q.reasm) (entry : (keyOf (ss.val[atIdx.val]'hvl).key, r) ∈ st.q.reasm)
    (due : r.deadline ≤ eff.val) (unfinished : ¬ ∃ n z, Finished r n z) (held : st.q.held = none) :
    ReasonedStep c₀ st (.evolved (.normal (.refused (.ended eff.val (keyOf (ss.val[atIdx.val]'hvl).key)) no)))
      { st with q := endLost st.q (keyOf (ss.val[atIdx.val]'hvl).key) no } :=
  ⟨⟨.loses (ended.loses entry due unfinished held), IpEvolvedEv.noEnd4 rfl⟩,
    by unfold Reasoned6; rw [host]; exact ended.due_all table entry, .of_no_more le_rfl⟩

end IpLayerTop
