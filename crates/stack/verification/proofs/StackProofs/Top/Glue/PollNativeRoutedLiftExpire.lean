import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Routed.Readied
import StackProofs.Top.Glue.PollControlEnds
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeReasmSweep
import StackProofs.Top.Glue.PollNativeStaticRoutes6Clean

/-! # The ends of reassemblies, read on the stack's memory

IP proves what `Ip::expire` leaves (`expire_routed`). Here is what the stack reads of it: its own invariant, a silent
run, and the table (`ReasmSweep`). -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_ip
open IpLayerHost IpLayerTop IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s s1 : StackDriven.IpState im}
  {st st1 : IpEvolvedState} {clock : U64} {h : Hosted} {es : List IpNativeRoutedEv}

/-- The event shows nothing at the layer boundaries and happens at `t`. -/
def _root_.IpLayerTop.IpNativeRoutedEv.SilentAt (c₀ : Config) (t : Nat) (ev : IpNativeRoutedEv) : Prop :=
  ipNativeRoutedBelow c₀ ev = [] ∧ ipNativeRoutedAbove c₀ ev = [] ∧
    ipNativeRoutedUp c₀ ev = [] ∧ ipNativeRoutedDown c₀ ev = [] ∧ ipNativeRoutedTime c₀ ev = some t

theorem _root_.IpLayerTop.Between.silent {t : Nat} {ev : IpNativeRoutedEv} (between : Between t ev) :
    ev.SilentAt c₀ t := by
  have shows := between.shows (c₀ := c₀)
  exact ⟨by simpa using shows.below, shows.above _ (.head _), shows.up _ (.head _), shows.down _ (.head _), between.timed⟩

/-- The two states as IP's own theorems read them. -/
theorem IpNativeRoutedInv.at_ (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q)
    (stored : ReasmV6Inv (hostOf c e4 e6 g4 g6) st.q.reasm) (unfinished : ∀ e ∈ st.q.reasm, ¬ ∃ n z, Finished e.2 n z)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (anyIp : st.anyIp = c.any_ip) (addresses4 : st.addrs4 = e4)
    (routes4 : st.tried4 = r4) (routes6 : st.tried6 = r6)
    (noStale : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths) (clean6 : IpNativeStaticRoutes6Clean r6 st.q.paths)
    (idKey : c.ipv4_id_key = c₀.ipv4_id_key) :
    RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, g4, g6⟩ s st :=
  { inv := inv.routed, stored, unfinished, host, anyIp, addresses4, routes4, routes6, idKey
    entries4 := noStale.resolve_left, entries6 := clean6 }

/-- The text asks of each event what IP gives. -/
theorem _root_.IpLayerTop.Readied.accounted (ready : Readied (ipMem im) c₀ h clock s st es s1 st1) :
    AccountedRun c₀ st es st1 :=
  runs_step_mem ready.run.runs fun e inside _ _ one => accountedStep_of_reasoned one (ready.between e inside)

section Ended

variable (ended : Ended (ipMem im) c₀ h clock s st es s1 st1)
include ended

theorem _root_.IpLayerTop.Ended.native
    (inv : IpNativeRoutedInv h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s st.q) :
    IpNativeRoutedInv h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s1 st1.q :=
  .of_routed ended.at_.inv (by rw [ended.rest, ended.host]; exact inv.six.held_assigned)

/-- The text asks of each end what IP gives. -/
theorem _root_.IpLayerTop.Ended.accounted : AccountedRun c₀ st es st1 := ended.readied.accounted

theorem _root_.IpLayerTop.Ended.runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st1 :=
  ended.accounted.steps

theorem _root_.IpLayerTop.Ended.none_expired (none_ : es = []) : s1 = s ∧ st1 = st := by
  subst none_
  exact ⟨ended.idle.elim (·.2) fun some_ => absurd rfl some_.1, runs_nil_eq (init := (· = st)) ended.run.runs⟩

theorem _root_.IpLayerTop.Ended.now_eq (some_ : es ≠ []) : s1.host.now = clock :=
  ended.idle.elim (fun none_ => absurd none_.1 some_) (·.2)

theorem _root_.IpLayerTop.Ended.swept (inv : IpNativeRoutedInv c e4 e6 r4 r6 g4 g6 s st.q) :
    ReasmSweep clock.val s st s1 st1 (es.filterMap (·.reasmEnd)) where
  count := ended.count
  data_max := ended.data_max
  holding := ended.holding
  settings := by rw [ended.rest]
  sent4 := by rw [ended.rest]
  reasm_subset := ended.kept
  kept := fun entry member later => by
    obtain ⟨_, table⟩ := inv.reasm
    rw [ended.left]
    refine List.mem_filter.mpr ⟨member, decide_eq_true fun e inside same => ?_⟩
    rcases ended.ends e inside with ⟨_, rfl⟩ | ⟨k, r, named, held, due⟩
    · cases same
    cases named.symm.trans same
    rw [IpLayerReassemble.pairwise_unique_val table.pairwise held member] at due
    omega
  ended := fun x member => by
    obtain ⟨e, inside, shown⟩ := List.mem_filterMap.mp member
    rcases ended.ends e inside with ⟨_, rfl⟩ | ⟨k, r, named, held, due⟩
    · cases shown
    · exact ⟨k, r, Option.some.inj (shown.symm.trans named), held, due⟩
  limit_last := fun four => congrArg (·.last) (ended.limit fun e inside source destination id named =>
    four _ (List.mem_filterMap.mpr ⟨e, inside, named⟩) source destination id rfl)

end Ended

end StackGlue.Poll
