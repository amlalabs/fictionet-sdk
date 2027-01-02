import IpLayer.Lemmas.Reconfig.Ipv4
import IpLayer.Lemmas.V6.Arrive.Keep6
import IpLayer.Top.Routed.ExpireKey
import IpLayer.Top.Routed.Takes6
import IpLayer.Top.Routed.Upper6
import IpLayer.Top.Routed.Aged
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Routed.SettleOwed
import IpLayer.Top.Runs.TakenStep

/-! # What `v6.keep` finds and leaves on a host with any static routes

`RoutedAt.expires6`: the reassemblies that are due end before the fragment. `Next6.routed`: the states agree with the
table it leaves. `frag6_told`: a fragment it keeps had no reason to be dropped. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- The table of reassemblies, read with the IPv4 addresses of the host that opened them. -/
theorem RoutedAt.table6 (at_ : RoutedAt mem c₀ h s st) :
    ∃ tables, protocolConfig6 tables = protocolConfig6 h.host ∧ Table6 mem tables s.reasm st.q.reasm := by
  obtain ⟨cfg, table⟩ := at_.inv.reasm
  exact ⟨{ h.host with local4 := cfg.local4, broadcast4 := cfg.broadcast4, groups4 := cfg.groups4 }, rfl,
    { inv := IpLayerReconfig.reasmInv_same4 table rfl, none_held := at_.inv.holdNone, stored := at_.stored
      sound := fun e inside => at_.inv.sound e.1 e.2 inside }⟩

/-- The two states agree with the table that `v6.keep` leaves. -/
theorem _root_.IpLayerV6.Next6.routed {tables : HostConfig} {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {entries : List (Key × Reassembly)} (next : Next6 mem tables s.reasm st.q.reasm r' entries)
    (native : protocolConfig6 tables = protocolConfig6 h.host) (at_ : RoutedAt mem c₀ h s st)
    (unfinished : ∀ e ∈ entries, ¬ ∃ n z, Finished e.2 n z)
    (places : State.taken { st.q with reasm := entries } ≤ st.q.slots) :
    RoutedAt mem c₀ h { s with reasm := r' } { st with q := { st.q with reasm := entries } } :=
  { at_ with
    inv := at_.inv.with_table next.inv next.sound next.added next.count next.data_max
      (next.none_held.trans (next.count.trans at_.inv.holdNone.symm)) places
    stored := by have := next.stored; rw [ReasmV6Inv, native] at this; exact this
    unfinished }

/-- **Before the fragment of the datagram `key`** the reassemblies end that must, and the learned path MTUs age, so that
the state of the rules has the time of the call. -/
theorem RoutedAt.expires6 (at_ : RoutedAt mem c₀ h s st) (later : s.host.now.val ≤ now.val) (again : callNow now = now)
    {key : reasm.Key} {s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {es : List IpNativeRoutedEv} {st1 : IpEvolvedState}
    (ended : ExpiredKey mem c₀ h now (keyOf key) s st es s1 st1) (placed : ¬ Whole.Unplaced st1.q (keyOf key)) :
    ∃ before st2 tables,
      ReasonedRun c₀ st (hostIds s.host) before st2 (hostIds { s1.host with now }) ∧
      (∀ e ∈ before, Between now.val e) ∧ RoutedAt mem c₀ h { s1 with host := { s1.host with now } } st2 ∧
      st2.q.aged = now.val ∧ protocolConfig6 tables = protocolConfig6 h.host ∧
      Ready6 mem tables st2.q now.val s1.reasm (keyOf key) ∧ s1.reasm.data_max = s.reasm.data_max ∧
      st2.q.reasm.length ≤ st.q.reasm.length ∧ st2 = { st with q := st2.q } ∧
      st2.q.paths.routes = st.q.paths.routes ∧ st2.q.six = st.q.six ∧ redirOf s1.host = redirOf s.host := by
  have small : now.val < U64.max := by have := congrArg UScalar.val again; rw [callNow_val] at this; scalar_tac
  have reached : s1.host.now.val ≤ now.val := by
    rcases ended.idle with ⟨-, rfl⟩ | ⟨-, clocked⟩
    · exact later
    · rw [clocked]
  have clocked : RoutedAt mem c₀ h { s1 with host := { s1.host with now } } st1 :=
    ended.at_.with_host (left := st1.q.owed) (ended.at_.inv.withNow reached small) rfl
  obtain ⟨e, q, ages, still, between, at1, same⟩ := clocked.ages
  obtain ⟨tables, native, table⟩ := clocked.table6
  have entries : q.reasm = st1.q.reasm := by rw [same]
  have slots : st1.q.slots = s1.reasm.count.val := clocked.inv.slotsFrozen
  refine ⟨_, _, tables, (ended.run.idle (hostIds_idle (host' := { s1.host with now }) rfl reached)).snoc ages (still _),
    fun e inside => ?_, at1, by rw [same], native, ?_, ended.data_max, ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp inside with inside | inside
    · exact ended.between e inside
    · rw [List.mem_singleton.mp inside]; exact between
  · dsimp only
    exact
      { table := by rw [entries]; exact table
        free := at1.inv.heldNone, unfinished := at1.unfinished, placed := by rw [same]; exact placed, slots := at1.inv.slotsFrozen
        unexpired := by rw [entries]; exact ended.unexpired
        none_due := by
          rw [entries, show q.slots = st1.q.slots by rw [same]]
          obtain ⟨_, before⟩ := at_.inv.reasm
          exact fun absent full => IpLayerExpire.full_none_due before (by rw [ended.left]; exact List.filter_subset_self _)
            table.inv.pairwise ended.none_due absent (by rw [← ended.count, ← slots]; exact full) }
  · dsimp only
    rw [entries, ended.left]
    exact List.length_filter_le _ _
  · dsimp only
    rw [ended.rest]
  · dsimp only
    rw [same, ended.rest]
  · dsimp only
    rw [same, ended.rest]
  · rw [ended.host]; rfl

/-- A step of the rules for a packet to an address that the host takes in, or holds, is one of IP's record. -/
theorem reasonedStep6 {p : List UInt8} {destination : U128} (to_ : destination6 p = natBytes 16 destination.val)
    (aged : st.q.aged = now.val) {ev : Whole.Ev} (silent : ¬ ev.SetsHost) (ordinary : ¬ ev.Reconfig)
    (other : endsReasm4 ev = false) (plain : hasTakenRule ev = false) {q : Whole.State}
    (step : Whole.Step (hostConfigTaking (st.hostConfig c₀) (st.takenFor6 c₀ now p)) ipChoices st.q ev q)
    (owed : q.owed = st.q.owed) (reason : Reasoned6 c₀ st (routedEv ev now (st.takenFor6 c₀ now p) none)) (stays : st.after ev q = { st with q } := by rfl) :
    ReasonedStep c₀ st (routedEv ev now (st.takenFor6 c₀ now p) none) { st with q } :=
  ⟨routedEv_step (router := none) to_ silent ordinary other (fun _ => .inl aged.symm) nofun (takenStep_of_plain plain step)
    stays,
    reason, .of_no_more (by rw [owed])⟩

/-- A fragment that is kept in a slot had no reason to be dropped. -/
theorem frag6_told {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {t : Nat} {p : List UInt8} {group : Bool}
    {position field : Nat} (step : Whole.Step cfg ch q (.frag6 t p group position field) q')
    (loopback : q.loopback = cfg.loopback) (some_ : (piece6 p (limit6 p) position).bytes ≠ []) (near : position ≤ 128)
    (fits : (piece6 p (limit6 p) position).finish ≤ room6 cfg q) :
    ¬ Dropped6 cfg q.loopback p ∧ ¬ IpLayerAcceptance.Runs.FragDrop6 cfg q p position := by
  obtain ⟨-, well, addressed, walk, -, _, opened, -⟩ := step
  refine ⟨not_dropped6 well addressed (.inr ⟨_, _, walk⟩) loopback ((fragment_short walk).trans_lt (by decide)), ?_⟩
  rintro (none_ | far | ⟨long, -⟩ | full)
  · exact some_ none_
  · omega
  · omega
  · rcases opened with ⟨-, ⟨room, -⟩, -⟩ | ⟨r, here, -⟩
    · have := full.1; omega
    · exact full.2 r here

end IpLayerTop
