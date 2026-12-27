import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Arrive
import IpLayer.Top.Form.Stays
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedOwes
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedHeld
import IpLayer.Lemmas.SpecFields.StepArrive
import StackProofs.Top.Glue.PollIpStaleDrops

/-! Full evolved IPv4 packet arrival (`ipEvolvedAt_arrive_v4`) directly on
`IpEvolvedAt` against `ipEvolvedRfc`, covering malformed/unaddressed packets,
IPv4 fragmentation (with `HeldThen`), whole-datagram delivery (with `refused`),
and `LeftOwed` control-only drops across live static routes `r4`/`r6`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerReassemble
open IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open scoped Classical

set_option autoImplicit false

namespace StackGlue.Poll

section EvolvedArriveV4

variable {R MB : Usize}

/-- An untimed delivery step hands up no ICMP error: the error answer is timed. -/
theorem v4_deliver_untimed_no_error
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128}
    {q0 q1 : Whole.State} {ev : Whole.Ev} {w : _} {k : _} {u' : _} {pr : _} {er : _}
    (hstep : Whole.Step (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none none) ipChoices q0 ev q1)
    (htn : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time ev = none)
    (hbelow : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below ev = [.input (.ipv4 w k)])
    (hup_ev : (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up ev = [u'])
    (hru : ReadUp4 (.Upward (.Error pr er)) u') : False := by
  cases u' with
  | upward up' =>
    cases up' with
    | error _ _ =>
      cases ev with
      | recv4 _ _ out0 =>
        simp only [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at hup_ev
        cases out0 with
        | none | transport _ _ => cases hup_ev
        | error _ _ =>
          have hst0 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 _ q1 := hstep
          rcases (step_recv4_facts hst0).receive with hacc | href
          · exact hacc.right.left
          · cases href.right
      | icmp4 _ _ _ _ _ _ | frag4 _ _ _ | discardOverlap4 _ _ _ => cases htn
      | _ => exact absurd hbelow (by simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps])
    | _ => exact False.elim hru
  | _ => exact False.elim hru

/-- If appending one own, in-clock event `evD` to `es` is `OnTime`, then `es`
itself is `OnTime` (used for `Held` states where `releaseHeld` drains the held
slot without external I/O). -/
theorem ipEvolved_onTime_of_own_drop
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l0 es : List IpEvolvedEv} {evD : IpEvolvedEv} {t : Nat}
    (hOwn : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).Own evD)
    (hAtD : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t [evD])
    (hOn : Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 (es ++ [evD]) t t) :
    Machines.Calls.OnTime (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) l0 es t t := by
  intro hrec
  obtain ⟨ext, hown, hfrom, hfin⟩ := hOn hrec
  refine ⟨evD :: ext, ?_, ?_, ?_⟩
  · intro e he; rcases List.mem_cons.mp he with rfl | he'; exact hOwn; exact hown e he'
  · intro e he te hte
    rcases List.mem_cons.mp he with rfl | he'
    · rw [hAtD e (List.mem_singleton.mpr rfl) te hte]
    · exact hfrom e he' te hte
  · simpa [List.append_assoc] using hfin

/-- `Kept` is preserved when appending a control-only `.offered b` marker to `h`. -/
theorem ipEvolved_kept_offered
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l : List IpEvolvedEv} {h : List IpEv}
    (b : fictionet_interface_packets.ToIp (Slice U8))
    (hk : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h) :
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l (h ++ [.offered b]) := by
  refine ⟨hk.1, ?_, ?_, ?_, ?_⟩
  · simpa [tookBelow_append, tookBelow] using hk.below
  · simpa [tookAbove_append, tookAbove] using hk.above
  · simpa [ups, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asUp] using hk.up
  · simpa [downs, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, Machines.Calls.Ev.asDown] using hk.down

theorem ipEvolvedBelow_eq_whole (c₀ : Config) (H : Whole.Hosts) (ev : Whole.Ev) (evE : IpEvolvedEv)
    (h : evE = .normal ev ∨ ∃ t sg4 sg6, evE = .routed ev t sg4 sg6) :
    ipEvolvedBelow c₀ evE = (Whole.wholeAnyIds4 H ipChoices).below ev := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem ipEvolvedAbove_eq_whole (c₀ : Config) (H : Whole.Hosts) (ev : Whole.Ev) (evE : IpEvolvedEv)
    (h : evE = .normal ev ∨ ∃ t sg4 sg6, evE = .routed ev t sg4 sg6) :
    ipEvolvedAbove c₀ evE = (Whole.wholeAnyIds4 H ipChoices).above ev := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem ipEvolvedUp_eq_whole (c₀ : Config) (H : Whole.Hosts) (ev : Whole.Ev) (evE : IpEvolvedEv)
    (h : evE = .normal ev ∨ ∃ t sg4 sg6, evE = .routed ev t sg4 sg6) :
    ipEvolvedUp c₀ evE = (Whole.wholeAnyIds4 H ipChoices).up ev := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem ipEvolvedDown_eq_whole (c₀ : Config) (H : Whole.Hosts) (ev : Whole.Ev) (evE : IpEvolvedEv)
    (h : evE = .normal ev ∨ ∃ t sg4 sg6, evE = .routed ev t sg4 sg6) :
    ipEvolvedDown c₀ evE = (Whole.wholeAnyIds4 H ipChoices).down ev := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem ipEvolvedTime_eq_whole (c₀ : Config) (H : Whole.Hosts) (ev : Whole.Ev) (evE : IpEvolvedEv)
    (h : evE = .normal ev ∨ ∃ t sg4 sg6, evE = .routed ev t sg4 sg6) :
    ipEvolvedTime c₀ evE = (Whole.wholeAnyIds4 H ipChoices).time ev := by
  rcases h with rfl | ⟨_, _, _, rfl⟩ <;> rfl

theorem ipEvolved_latest_le_of_at
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {l es : List IpEvolvedEv} {t : Nat}
    (hl : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest l ≤ t)
    (hAt : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es) ≤ t := by
  rw [IpLayerTop.latest_append]
  have hes : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest es ≤ t := by
    induction es with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have h1 : (((ipEvolvedRfc c₀ e4₀ g4 g6 six₀).time x).getD 0) ≤ t := by
        cases htx : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).time x with
        | none => simp
        | some tx => have := hAt x List.mem_cons_self tx htx; simp [this]
      have h2 := ih (fun y hy => hAt y (List.mem_cons_of_mem _ hy))
      exact Nat.max_le.mpr ⟨h1, h2⟩
  omega

private theorem ev_latest_none_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (h : ipEvolvedTime c₀ ev = none) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = 0 := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem ev_latest_some_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    (ev : IpEvolvedEv) (t : Nat) (h : ipEvolvedTime c₀ ev = some t) :
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest [ev] = t := by
  simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, h]

private theorem runs_init_of_ctor
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop} {l : List IpEvolvedEv} {st : IpEvolvedState}
    (h : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st) :
    IpEvolvedRuns c₀ e4₀ g4 g6 six₀ l st :=
  runs_any_start h

private theorem ipEvolved_runs_append
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {l es : List IpEvolvedEv} {st st' : IpEvolvedState}
    (h1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) l st)
    (h2 : Machines.Rfc.Runs (· = st) (IpEvolvedStep c₀) es st') :
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ es) st' := by
  induction h2 with
  | nil h0 => subst h0; simpa using h1
  | snoc _ hstep ih => rw [← List.append_assoc]; exact .snoc ih hstep

private theorem outTooBig_silent_prefix
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    {t : Nat} {drops : List StackBoundary.Frame} {q0 : Whole.State}
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hRuns : Machines.Rfc.Runs (· = st.q) (Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices) (drops.map (.outTooBig t)) q0) :
    let pre := (drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal
    Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) { st with q := q0 } ∧
    Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ pre) h ∧
    (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t pre ∧
    (drops = [] → (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = s.host.now.val) ∧
    (drops ≠ [] → (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = max s.host.now.val t) := by
  intro pre
  have hnr : ∀ ev ∈ drops.map (Whole.Ev.outTooBig t), ¬ ev.Reconfig := by
    intro ev hev; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; intro hr; cases hr
  have hrunPre : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) { st with q := q0 } :=
    ipEvolved_runs_append atSt.runs (runs_normal_of_whole atSt.hostConfig_eq hnr
      (fun ev hev hs => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; cases hs) hRuns
      (fun ev hev => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
      fun ev hev _ _ => by obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
  have hB : pre.flatMap (ipEvolvedBelow c₀) = [] := List.flatMap_eq_nil_iff.mpr (fun e he => by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
  have hA : pre.flatMap (ipEvolvedAbove c₀) = [] := List.flatMap_eq_nil_iff.mpr (fun e he => by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
  have hU : pre.flatMap (ipEvolvedUp c₀) = [] := List.flatMap_eq_nil_iff.mpr (fun e he => by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
  have hD : pre.flatMap (ipEvolvedDown c₀) = [] := List.flatMap_eq_nil_iff.mpr (fun e he => by
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he; obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev; rfl)
  have hkeptPre : Kept (ipEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ pre) h := by
    have := kept_evolved_append (xs := []) (runs_init_of_ctor hrunPre) atSt.kept
      (by simpa [tookBelow] using hB) (by simpa [tookAbove] using hA)
      (by simp [ups, hU]) (by simp [downs, hD])
    simpa using this
  have hAtPre : (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).At t pre := by
    intro e he te hte
    obtain ⟨ev, hev, rfl⟩ := List.mem_map.mp he
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hev
    change some t = some te at hte; injection hte with hte; exact hte.symm
  have hlat_nil : drops = [] → (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = s.host.now.val := fun hn => by
    subst hn; simp [pre, atSt.now_eq]
  have hlat_cons : drops ≠ [] → (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest (l ++ pre) = max s.host.now.val t := by
    intro hne
    rw [IpLayerTop.latest_append, ← atSt.now_eq]
    have hpre_lat : ∀ ds : List StackBoundary.Frame, ds ≠ [] →
        (ipEvolvedRfc c₀ e4₀ g4 g6 six₀).latest ((ds.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) = t := by
      intro ds; induction ds with
      | nil => intro h0; exact absurd rfl h0
      | cons d ds ih =>
        intro _
        cases ds with
        | nil => simp [Machines.Rfc.latest, ipEvolvedRfc, Machines.Rfc.ofSteps, ipEvolvedTime, Whole.whole]
        | cons d2 ds2 =>
          have hsub := ih (by simp)
          have hcat : (((d :: d2 :: ds2).map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) =
              [.normal (.outTooBig t d)] ++ (((d2 :: ds2).map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal) := rfl
          rw [hcat, IpLayerTop.latest_append, ev_latest_some_v4 _ t rfl, hsub, Nat.max_self]
    rw [hpre_lat drops hne]
  exact ⟨hrunPre, hkeptPre, hAtPre, hlat_nil, hlat_cons⟩

/-- Exact `IpEvolvedArrives` for IPv4 packets `.Packet (.Ipv4 p link)` directly
on `IpEvolvedAt`, preserving retained legacy IPv4 reassemblies and owed frames
and handling live static routes `r4`/`r6`. Completely unconditional when
`r4 = [] ∧ r6 = []`. -/
theorem ipEvolvedAt_arrive_v4
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (p : Slice U8) (link : fictionet_interface_packets.LinkCast)
    (atSt : IpEvolvedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hns : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) st.q.paths)
    (hredir4 : r4 = [] ∨ s.host.redirect4_set = false)
    (htie : Routes4NoBcastTie e4 r4)
    (plain4 : c.any_ip = false ∨ r4 = []) :
    IpEvolvedArrives c₀ e4₀ g4 g6 six₀ ctor s l h now (.Packet (.Ipv4 p link)) := by
  set r := ipEvolvedRfc c₀ e4₀ g4 g6 six₀
  set m := StackDriven.Prepare.ipTakes R MB
  set t := r.clock l now
  have hclk : t = max (min now.val (U64.max - 1)) s.host.now.val := ipEvolvedRfc_clock_eq atSt now
  have ht : t = max (callNow now).val s.host.now.val := by rw [hclk, callNow_val]
  have ht_lt : t < U64.max := by rw [hclk]; have := atSt.inv.nowBelowMax; omega
  have hmtu0 : c.mtu = c₀.mtu := by rw [atSt.cfgBase]
  have hunf := atSt.unfinished
  obtain ⟨h0, hset_branch, hinv0, ht0, hleft0, hset0, hredir0, hs0_sync⟩ := ipEvolved_v4_entered now atSt ht
  obtain ⟨s0, hs0def⟩ : ∃ s0 : StackDriven.IpState R MB, s0 = { s with host := h0 } := ⟨_, rfl⟩
  have hs0h : s0.host = h0 := by rw [hs0def]
  rw [← hs0def] at hinv0
  subst hs0h
  have hs0_le : s.host.now.val ≤ s0.host.now.val := by
    rcases hs0_sync with hnw | hnw
    · rw [hnw]
    · rw [hnw, ht]; exact Nat.le_max_right _ _
  have hsync0 : ∀ {q : Whole.State} {es : List IpEvolvedEv}, q.aged = st.q.aged →
      r.latest (l ++ es) = s.host.now.val →
      (q.aged = s0.host.now.val ∧ s0.host.now.val = r.latest (l ++ es)) ∨ s0.host.now.val = t := by
    intro q es hq hlat
    rcases hs0_sync with hnw | hnw
    · left; rw [hq, atSt.aged, hlat, hnw]; exact ⟨rfl, rfl⟩
    · exact Or.inr hnw
  have hns0 : r4 = [] ∨ NoStaleRoute4 (redirOf s0.host) st.q.paths := by
    rw [hredir0]; exact hns
  have hredir40 : r4 = [] ∨ s0.host.redirect4_set = false := by
    rw [hset0]; exact hredir4
  obtain ⟨a, s', harr4⟩ := v4_arrive_evolved (s := s0) (plain4 := plain4)
    atSt.hostConfig_eq atSt.routes4Eq atSt.routes6Eq hinv0 atSt.v6_entries hunf hmtu0
    hns0 hredir40 htie (callNow now) t ht0 ht_lt link p
  have harr : m.arrive s now (.Packet (.Ipv4 p link)) = ok (a, s') := by
    change Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
      (StackEffect.Tx.ipMem R MB) s now (.Packet (.Ipv4 p link)) = ok (a, s')
    unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.arrive
    simp only [call_time_eq, hset_branch, Std.bind_ok, bind_ok]; have run := harr4.run; rw [hs0def] at run; exact run
  refine ⟨a, s', harr, by cases a <;> trivial, ?_⟩
  rcases harr4.outcome with ⟨hs_eq, out, hstep, hout⟩ | hfp | ⟨hs'_eq, hdr, cast, hdp⟩
  · -- Case 1: Malformed or unaddressed/acquiring (state unchanged, single untimed `.recv4` step)
    left
    let ev1 : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) out)
    have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ [ev1]) st :=
      atSt.snoc_normal hstep (by intro hr; cases hr)
    have hAt1 : r.At t [ev1] := by intro x hx tx htx; have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; cases htx
    have hlat1 : r.latest (l ++ [ev1]) = s.host.now.val := by
      rw [IpLayerTop.latest_append, ev_latest_none_v4 _ rfl, Nat.max_zero, atSt.now_eq]
    rcases hout with ⟨rfl, rfl⟩ | ⟨u, rfl, hup_eq, hru, htr⟩
    · have hkept1 := ipEvolved_kept_snoc (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done)
        (runs_init_of_ctor hrun1) atSt.kept
        (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, ev1, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev1, tookAbove, answer])
        .nil .nil
      obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s0) (places := by rw [← hs_eq]; ip_places) (st' := st)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv0 atSt.v6_entries hkept1
        (by rw [hlat1]; exact hs0_le) hAt1 (hsync0 rfl hlat1)
      exact ⟨es', (fun _ => by rw [hs_eq]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · have hkept1 := ipEvolved_kept_snoc (xs := .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u))
        (runs_init_of_ctor hrun1) atSt.kept
        (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, ev1, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
        (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ev1, tookAbove, answer])
        (by change List.Forall₂ _ [Told.record u] _; rw [show ipEvolvedUp c₀ ev1 = [.upward out] from hup_eq]; exact .cons (readUp4_to_reading u (.upward out) hru) .nil)
        .nil
      obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s0) (places := by rw [← hs_eq]; ip_places) (st' := st)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv0 atSt.v6_entries hkept1
        (by rw [hlat1]; exact hs0_le) hAt1 (hsync0 rfl hlat1)
      have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
      have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s0.host.now.val := by
        intro pr er hu; rw [hu] at hru
        cases out with
        | none | transport _ _ => exact False.elim hru
        | error _ _ =>
          exfalso; rcases (step_recv4_facts hstep).receive with hacc | href
          · exact hacc.right.left
          · cases href.right
      refine ⟨es', (fun _ => by rw [hs_eq]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
      injection hx with hx; subst hx; rw [hs_eq]
      exact ipEvolvedRel_refused_v4 (plain4 := plain4) now u atSt' htr herr_now hupward why hbu
  · -- Case 2: Fragment handled by `v4_fragment_evolved`
    left
    obtain ⟨s1, q0, pre, hpre, hinv1, hinv6_1, _, _, _, hbody⟩ := hfp.after_pre
    replace hpre := hpre.run
    let st0 : IpEvolvedState := { st with q := q0 }
    have hrunPre : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ pre) st0 :=
      ipEvolved_runs_append atSt.runs hpre.runs
    obtain ⟨hkeptPre, hAtPre, hlatPre⟩ := SilentRun.log (r := r) hpre rfl rfl rfl rfl rfl
      ⟨_, runs_init_of_ctor hrunPre⟩ atSt.kept (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _)
    obtain ⟨hnowPre, hagedPre⟩ : r.latest (l ++ pre) ≤ s1.host.now.val ∧
        ((q0.aged = s1.host.now.val ∧ s1.host.now.val = r.latest (l ++ pre)) ∨ s1.host.now.val = t) := by
      by_cases none_ : pre = []
      · obtain ⟨same, sameQ⟩ := hpre.none_ended none_
        have hlat0 : r.latest (l ++ pre) = s.host.now.val := by rw [none_, List.append_nil, atSt.now_eq]
        rw [same]
        exact ⟨by rw [hlat0]; exact hs0_le, hsync0 (congrArg (·.aged) sameQ) hlat0⟩
      · exact ⟨by rw [hlatPre none_, hpre.now_eq none_], .inr (hpre.now_eq none_)⟩
    have hhc0 : st0.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      unfold IpEvolvedState.hostConfig IpEvolvedState.hosts; rw [atSt.addrs4Eq]; exact hostsOfConfig_now atSt.cfgBase hinv1.six (hinv1.gateway4.trans (congrArg RfcFormIpReading.ipGateway4 (congrArg Config.gateway4 atSt.cfgBase))) hinv1.loopback hinv1.timeout4
    rcases hbody with ⟨rfl, hs1_eq, hstep_d⟩ | ⟨rfl, hnow_t, q1, hstep1, hrest⟩ |
        ⟨rfl, hnow_t, q1, hstep1, ⟨hhd⟩, hinv6_q1, _, _, _, _⟩ |
        ⟨rfl, hnow_t, ev1, q', hev1, hstep_ov, hinv', hinv6', _, _, _, _⟩
    · -- Subcase 2a: Dropped fragment (`.recv4 ... .none`)
      let evD : IpEvolvedEv := .normal (.recv4 (wire p.val) (castOf link) .none)
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [evD])) st0 := by
        rw [← List.append_assoc]; exact .snoc hrunPre (IpEvolvedStep.normal id q0 (by intro hr; cases hr) (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep_d))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evD])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact ipEvolved_kept_snoc (runs_init_of_ctor hrun1) hkeptPre
          (by simp [ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps, evD, tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by simp [ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, evD, tookAbove, answer]) .nil .nil
      have hAt1 : r.At t (pre ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAtPre x hx tx htx
        · have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; cases htx
      have hlat1 : r.latest (l ++ (pre ++ [evD])) = r.latest (l ++ pre) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_none_v4 _ rfl, Nat.max_zero]
      obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s1) (places := by rw [← hs1_eq]; ip_places) (st' := st0)
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv1 hinv6_1 hkept1
        (by rw [hlat1]; exact hnowPre) hAt1 (by rw [hlat1]; exact hagedPre)
      exact ⟨es', (fun _ => by rw [hs1_eq]; exact ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 2b: Placed fragment (`.frag4` + optional `V4FragPostStepEvolved`)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      have hrun1a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) ((l ++ pre) ++ [.normal ev1]) { st0 with q := q1 } :=
        .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1a : Kept r RfcFormIpReading.ipReading ((l ++ pre) ++ [.normal ev1]) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) :=
        ipEvolved_kept_snoc (runs_init_of_ctor hrun1a) hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hnow1a : s'.host.now.val = r.latest ((l ++ pre) ++ [.normal ev1]) := by
        rw [IpLayerTop.latest_append, ev_latest_some_v4 _ t htm1', hnow_t]
        have : r.latest (l ++ pre) ≤ t := ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      have hAt1a : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      rcases hrest with ⟨hinv', hinv6', _, _, _, _⟩ | ⟨drops, left, ev2, sg4, q2, hmade, hsil, _, _, _⟩
      · have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
          simpa [List.append_assoc] using hrun1a
        obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := s') (st' := { st0 with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6'
          (by simpa [List.append_assoc] using hkept1a) (by simpa [List.append_assoc] using hnow1a) hAt1a (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      · let ev2E : IpEvolvedEv := match (generalizing := false) sg4 with | none => .normal ev2 | some _ => .routed ev2 t sg4 none
        have hev2_form : ev2E = .normal ev2 ∨ ∃ t' s4' s6', ev2E = .routed ev2 t' s4' s6' := by
          cases sg4 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, some gw, none, rfl⟩
        have hhc1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
          have h6 := Whole.step_six hstep1
          have hn := Whole.step_now (H := st0.hosts c₀) hstep1 hns1
          rw [← hhc0]; show (({ st0 with q := q1 } : IpEvolvedState).hosts c₀).now q1 = (st0.hosts c₀).now st0.q
          rw [← hn]; simp only [IpEvolvedState.hosts, h6]; rfl
        obtain ⟨es2, hrunD, hbelD, habvD, hupD, hdwnD, htmD⟩ :=
          evolved_drops (st := { st0 with q := q1 }) hhc1 (hmade.run t)
        have hrunDa := runs_append_list hrun1a hrunD
        have hkeptDa : Kept r RfcFormIpReading.ipReading (((l ++ pre) ++ [.normal ev1]) ++ es2)
            (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          have := kept_evolved_append (xs := []) (h := h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done)
            (runs_init_of_ctor hrunDa) hkept1a (by simpa [tookBelow] using hbelD) (by simpa [tookAbove] using habvD)
            (by rw [hupD]; exact .nil) (by rw [hdwnD]; exact .nil)
          rwa [List.append_nil] at this
        have hhcD : ({ st0 with q := { q1 with owed := left } } : IpEvolvedState).hostConfig c₀ =
            hostOf c e4 e6 st.groups4 st.groups6 := hhc1
        have hstep2E : IpEvolvedStep c₀ { st0 with q := { q1 with owed := left } } ev2E { st0 with q := q2 } := by
          cases hsg : sg4 with
          | none =>
            dsimp only [ev2E]; rw [hsg]
            refine (IpEvolvedStep.normal_stays (Whole.not_setsHost_of_above_nil hsil.above_nil) q2 hsil.not_reconfig ?_ (Whole.readsIds4_of_silent hsil.above_nil hsil.down_nil)
              (IpEvolvedState.after_of_below c₀ hsil.below_nil))
            change Whole.Step ({ st0 with q := { q1 with owed := left } }.hostConfig c₀) ipChoices { q1 with owed := left } ev2 q2
            rw [hhcD]; simpa [hsg, hostConfigWithStatic] using hsil.step
          | some gw =>
            dsimp only [ev2E]; rw [hsg]
            have htm2 : (Whole.wholeAnyIds4 (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) ipChoices).time ev2 = some t := by
              change ipEvolvedTime c₀ (.normal ev2) = some t
              rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ (Or.inl rfl)]
              rcases hsil.time_ok with ⟨_, hnone⟩ | hts
              · rw [hsg] at hnone; cases hnone
              · exact hts
            refine ⟨(Whole.not_setsHost_of_above_nil hsil.above_nil), hsil.not_reconfig, Or.inr htm2, fun gw' hgw' => ?_, (fun _ hc => by cases hc), q2, .quiet ?_ (Whole.readsIds4_of_silent hsil.above_nil hsil.down_nil), 
              by rw [IpEvolvedState.after_of_below c₀ hsil.below_nil]⟩
            · exact (hsil.route_ok gw' (by rw [hsg]; exact hgw')).imp fun _ best => longest4_set (atSt.routes4Eq ▸ best)
            · rw [hhcD]; simpa [hsg] using hsil.step
        have hrun2a : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀)
            ((((l ++ pre) ++ [.normal ev1]) ++ es2) ++ [ev2E]) { st0 with q := q2 } := .snoc hrunDa hstep2E
        have hbel2 : ipEvolvedBelow c₀ ev2E = [] := by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.below_nil
        have habv2 : ipEvolvedAbove c₀ ev2E = [] := by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.above_nil
        have hup2 : ipEvolvedUp c₀ ev2E = [] := by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.up_nil
        have hdwn2 : ipEvolvedDown c₀ ev2E = [] := by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]; exact hsil.down_nil
        have htm2_opt : ipEvolvedTime c₀ ev2E = none ∨ ipEvolvedTime c₀ ev2E = some t := by
          rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev2 _ hev2_form]
          exact hsil.time_ok.imp (·.1) id
        have hkept2 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ ([.normal ev1] ++ es2 ++ [ev2E])))
            (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          have := ipEvolved_kept_snoc (xs := []) (runs_init_of_ctor hrun2a) hkeptDa
            (by simpa [tookBelow] using hbel2) (by simpa [tookAbove] using habv2)
            (by simp [ups, hup2]) (by simp [downs, hdwn2])
          simpa [List.append_assoc] using this
        have hAt2 : r.At t (pre ++ ([.normal ev1] ++ es2 ++ [ev2E])) := by
          intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | (rfl | hx) | rfl
          · exact hAtPre x hx tx htx
          · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
          · change ipEvolvedTime c₀ x = some tx at htx; rw [htmD x hx] at htx; injection htx with htx; exact htx.symm
          · change ipEvolvedTime c₀ ev2E = some tx at htx
            rcases htm2_opt with htn | hts
            · rw [htn] at htx; cases htx
            · rw [hts] at htx; injection htx with htx; exact htx.symm
        have hnow2 : r.latest (l ++ (pre ++ ([.normal ev1] ++ es2 ++ [ev2E]))) ≤ s'.host.now.val := by
          rw [hnow_t]; exact ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAt2
        obtain ⟨es', st'', atSt', hAt', hOn', _, _⟩ := ipEvolved_close_le (s' := s') (st' := { st0 with q := q2 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
          (by simpa [List.append_assoc] using hrun2a) hsil.inv hsil.v6_entries hkept2 hnow2 hAt2 (Or.inr hnow_t)
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
    · -- Subcase 2c: Completed IPv4 reassembly (`a = .Held`)
      obtain ⟨ev1, hev1⟩ : ∃ ev1 : Whole.Ev, ev1 = .frag4 t (wire p.val) (castOf link) := ⟨_, rfl⟩
      rw [← hev1] at hstep1
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inl hev1)
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q1 } := by
        rw [← List.append_assoc]
        exact .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q1 hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep1)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1])) (h ++ [.below (.Packet (.Ipv4 p link))]) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact ipEvolved_kept_snoc (xs := [.below (.Packet (.Ipv4 p link))]) (runs_init_of_ctor hrun1) hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev1])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v4 _ t htm1', hnow_t]
        have : r.latest (l ++ pre) ≤ t := ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      let qRel : Whole.State := { q1 with reasm := q1.reasm.filter (fun e => decide (e.1 ≠ hhd.k)), held := none }
      obtain ⟨evC, hstepC, hbelC, habvC, silent, htmC⟩ : ∃ evC : Whole.Ev,
          Whole.Step (hostOf c e4 e6 st.groups4 st.groups6) ipChoices q1 evC qRel ∧
          ipEvolvedBelow c₀ (.normal evC) = [] ∧ ipEvolvedAbove c₀ (.normal evC) = [] ∧ evC.readsIds4 = false ∧
          (ipEvolvedTime c₀ (.normal evC) = none ∨ ipEvolvedTime c₀ (.normal evC) = some t) := by
        rcases hhd.outcome with ⟨hpne, _, hrecv, pr, d, rfl, _⟩ | ⟨hp1, hia, _, hri, ⟨pr, e, rfl, _⟩, hans⟩
        · exact ⟨.completeReasm4 hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.transport pr d),
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hrecv, (fun h => hpne h.1), by simp [qRel, hhd.heldEq]⟩,
            rfl, rfl, rfl, Or.inl rfl⟩
        · obtain ⟨act, ha⟩ := hans t q1.paths
          exact ⟨.completeReasmIcmp4 t hhd.k (wire hhd.unit.val) (castOf hhd.cast) (.error pr e) act [],
            ⟨hhd.r, hhd.n, hhd.z, hhd.body, hhd.code, hhd.memQ, hhd.kV4, hhd.finished, hhd.fitLimit, hhd.reasmBody,
              hhd.reasmEcn, hhd.fullEq, hhd.linkEq, hp1, hia.1, hri, q1.paths, q1.owed, ha, IpLayerRedirect.rerouted_refl _ _ _,
              by simp [qRel, hhd.heldEq, RfcFormIpReading.ipHostChoices]⟩,
            rfl, rfl, rfl, Or.inr rfl⟩
      let evD : IpEvolvedEv := .normal evC
      have hhc1 : ({ st0 with q := q1 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
        have h6 := Whole.step_six hstep1
        have hn := Whole.step_now (H := st0.hosts c₀) hstep1 hns1
        rw [← hhc0]; show (({ st0 with q := q1 } : IpEvolvedState).hosts c₀).now q1 = (st0.hosts c₀).now st0.q
        rw [← hn]; simp only [IpEvolvedState.hosts, h6]; rfl
      have hnrC : ¬ evC.Reconfig := Whole.not_reconfig_of_below_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) (ch := ipChoices) hbelC habvC
      have hrunD : IpEvolvedRuns c₀ e4₀ g4 g6 six₀ (l ++ ((pre ++ [.normal ev1]) ++ [evD])) { st0 with q := qRel } := by
        rw [← List.append_assoc]
        exact .snoc (runs_init_of_ctor hrun1) (IpEvolvedStep.normal_stays (Whole.not_setsHost_of_above_nil (H := hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) (ch := ipChoices) habvC) qRel hnrC (by change Whole.Step ({ st0 with q := q1 }.hostConfig c₀) _ _ _ _; rw [hhc1]; exact hstepC)
          (stays := IpEvolvedState.after_of_below c₀ hbelC))
      obtain ⟨sRel, owe0, _, hinvRel0, _, hsame0, _⟩ := v4_held_evolved_release (plain4 := plain4) hhd now none
      have howedRel : ∀ f ∈ qRel.owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 := fun f hf => by
        rw [← hmtu0]; have full := hinvRel0.owedWire f (by simpa [(hsame0 (Or.inl rfl)).2] using hf); exact ⟨full.1, full.2.1⟩
      have hAtEvD : r.At t [evD] := fun x hx tx htx => by
        have hxe := List.mem_singleton.mp hx; rw [hxe] at htx; change ipEvolvedTime c₀ evD = some tx at htx
        rcases htmC with htn | hts
        · rw [htn] at htx; cases htx
        · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hAtD : r.At t ((pre ++ [.normal ev1]) ++ [evD]) := by
        intro x hx tx htx; rcases List.mem_append.mp hx with hx | hx
        · exact hAt1 x hx tx htx
        · exact hAtEvD x hx tx htx
      have hOn1 : OnTime r l (pre ++ [.normal ev1]) t t :=
        ipEvolved_onTime_of_own_drop (evD := evD) ⟨hbelC, habvC⟩ hAtEvD
          (ipEvolved_onTime_of_runs atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm) hrunD rfl howedRel hAtD)
      refine ⟨pre ++ [.normal ev1], (fun h0 => absurd rfl h0), hAt1, hOn1, fun _ => ?_, (fun _ h0 => by cases h0)⟩
      exact ipEvolvedRel_heldThen_v4 (plain4 := plain4) (st := { st0 with q := q1 }) now atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
        hrun1 hinv6_q1 hkept1 hnow1 (by rw [hnow_t, hclk]; exact Nat.le_max_left _ _) hhd
    · -- Subcase 2d: The fragment and its reassembly are discarded for a partial overlap.
      obtain ⟨hbel1, habv1, hup1, hdwn1, htm1, hnr1, hns1⟩ :=
        fragment4_reads (H := .fixed (hostOf c e4 e6 st.groups4 st.groups6)) (ch := ipChoices) (.inr hev1)
      have htm1' : ipEvolvedTime c₀ (.normal ev1) = some t := by
        rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl)]; exact htm1
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [.normal ev1])) { st0 with q := q' } := by
        rw [← List.append_assoc]; exact .snoc hrunPre (IpEvolvedStep.normal_stays hns1 q' hnr1 (by change Whole.Step (st0.hostConfig c₀) _ _ _ _; rw [hhc0]; exact hstep_ov)
          (stays := IpEvolvedState.after_of_below c₀ hbel1))
      have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [.normal ev1])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
        rw [← List.append_assoc] at hrun1 ⊢
        exact ipEvolved_kept_snoc (runs_init_of_ctor hrun1) hkeptPre
          (by rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hbel1]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
          (by rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), habv1]; simp [tookAbove, answer])
          (by rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hup1]; exact .nil)
          (by rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev1 _ (Or.inl rfl), hdwn1]; exact .nil)
      have hAt1 : r.At t (pre ++ [.normal ev1]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl; exact hAtPre x hx tx htx
        change ipEvolvedTime c₀ (.normal ev1) = some tx at htx; rw [htm1'] at htx; injection htx with htx; exact htx.symm
      have hnow1 : s'.host.now.val = r.latest (l ++ (pre ++ [.normal ev1])) := by
        rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v4 _ t htm1', hnow_t]
        have : r.latest (l ++ pre) ≤ t := ipEvolved_latest_le_of_at (by rw [← atSt.now_eq, hclk]; exact Nat.le_max_right _ _) hAtPre
        omega
      obtain ⟨es', st'', atSt', hAt', hOn'⟩ := ipEvolved_close (s' := s') (st' := { st0 with q := q' })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6' hkept1 hnow1 hAt1 (Or.inr hnow_t)
      exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
  · -- Case 3: Whole datagram handled by `v4_deliver_evolved`
    obtain ⟨drops, q0, hrunsD, hq0_eq, hcase⟩ := hdp.outcome
    let pre := (drops.map (Whole.Ev.outTooBig t)).map IpEvolvedEv.normal
    obtain ⟨hrunPre, hkeptPre, hAtPre, hlatNil, hlatCons⟩ := outTooBig_silent_prefix atSt hrunsD
    have hhc0 : ({ st with q := q0 } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
      have hq6 : q0.six = st.q.six := by conv_lhs => rw [hq0_eq]
      have hqsl : q0.slots = st.q.slots := by conv_lhs => rw [hq0_eq]
      have hlb : q0.loopback = st.q.loopback := by conv_lhs => rw [hq0_eq]
      have hto : q0.timeout4 = st.q.timeout4 := by conv_lhs => rw [hq0_eq]
      have hgw : q0.gateway4 = st.q.gateway4 := by conv_lhs => rw [hq0_eq]
      simpa [IpEvolvedState.hostConfig, IpEvolvedState.hosts, Whole.Hosts.now, hq6, hqsl, hlb, hto, hgw] using atSt.hostConfig_eq
    have hinv6_0 : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q0.reasm := by
      have hqr : q0.reasm = st.q.reasm := by conv_lhs => rw [hq0_eq]
      rw [hqr]; exact atSt.v6_entries
    rcases hcase with ⟨sg4, ev, q1, hs⟩ | hl
    · -- Subcase 3a: Delivered (`V4DeliverStepEvolved`)
      left
      let evE : IpEvolvedEv := match (generalizing := false) sg4 with | none => .normal ev | some _ => .routed ev t sg4 none
      have hevE_form : evE = .normal ev ∨ ∃ t' s4' s6', evE = .routed ev t' s4' s6' := by
        cases sg4 with | none => exact Or.inl rfl | some gw => exact Or.inr ⟨t, some gw, none, rfl⟩
      have hstepE : IpEvolvedStep c₀ { st with q := q0 } evE { st with q := q1 } := by
        cases hsg : sg4 with
        | none =>
          dsimp only [evE]; rw [hsg]
          refine (IpEvolvedStep.normal_stays (Whole.not_setsHost_of_above_nil hs.above) q1 hs.not_reconfig ?_ (Whole.readsIds4_of_silent hs.above hs.down)
            (IpEvolvedState.after_of_below c₀ hs.below))
          change Whole.Step ({ st with q := q0 }.hostConfig c₀) ipChoices q0 ev q1
          rw [hhc0]; simpa [hsg, hostConfigWithStatic] using hs.step
        | some gw =>
          dsimp only [evE]; rw [hsg]
          have htm_ev : (Whole.wholeAnyIds4 (hostsOfConfig c₀ c₀.gateway4 [] [] [] ⟨[], [], none, none⟩ 0) ipChoices).time ev = some t := by
            change ipEvolvedTime c₀ (.normal ev) = some t
            rw [ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ (Or.inl rfl)]
            rcases hs.time with ⟨_, _, hnone, _, _⟩ | ⟨hts, _⟩
            · rw [hsg] at hnone; cases hnone
            · exact hts
          refine ⟨(Whole.not_setsHost_of_above_nil hs.above), hs.not_reconfig, Or.inr htm_ev, fun gw' hgw' => ?_, (fun _ hc => by cases hc), q1, .quiet ?_ (Whole.readsIds4_of_silent hs.above hs.down), 
              by rw [IpEvolvedState.after_of_below c₀ hs.below]⟩
          · obtain ⟨dst, best⟩ := hs.route_ok gw' (by rw [hsg]; exact hgw')
            rw [← atSt.routes4Eq] at best
            rw [ht0]
            exact ⟨dst, by simpa [callNow_val] using longest4_set best⟩
          · rw [hhc0]; simpa [hsg] using hs.step
      have hrun1 : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor) (IpEvolvedStep c₀) (l ++ (pre ++ [evE])) { st with q := q1 } := by
        rw [← List.append_assoc]; exact .snoc hrunPre hstepE
      have hbelE : ipEvolvedBelow c₀ evE = [.input (.ipv4 (wire p.val) (castOf link))] := by
        rw [ipEvolvedBelow_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hs.below
      have habvE : ipEvolvedAbove c₀ evE = [] := by
        rw [ipEvolvedAbove_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hs.above
      have hdwnE : ipEvolvedDown c₀ evE = [] := by
        rw [ipEvolvedDown_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hs.down
      have htm_e : ipEvolvedTime c₀ evE = (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ipChoices).time ev :=
        ipEvolvedTime_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form
      have hAt1 : r.At t (pre ++ [evE]) := by
        intro x hx tx htx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hAtPre x hx tx htx
        · change ipEvolvedTime c₀ evE = some tx at htx; rw [htm_e] at htx
          rcases hs.time with ⟨htn, _, _, _, _⟩ | ⟨hts, _⟩
          · rw [htn] at htx; cases htx
          · rw [hts] at htx; injection htx with htx; exact htx.symm
      have hnow1 : r.latest (l ++ (pre ++ [evE])) ≤ s'.host.now.val ∧
          ((q1.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ (pre ++ [evE]))) ∨ s'.host.now.val = t) := by
        rcases hs.time with ⟨htn, hnw, _, hdn, hq1ag⟩ | ⟨hts, hnw⟩
        · have hlat : r.latest (l ++ (pre ++ [evE])) = s.host.now.val := by
            rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_none_v4 _ (by rw [htm_e, htn]), Nat.max_zero, hlatNil hdn]
          have hsn : s'.host.now.val = s0.host.now.val := by rw [hs'_eq]; simp [hnw]
          rw [hsn]
          exact ⟨by rw [hlat]; exact hs0_le, hsync0 (by rw [hq1ag]) hlat⟩
        · have hnw_t : s'.host.now.val = t := by rw [hs'_eq]; dsimp only; rw [hnw, ht0]; simp [callNow_val]
          have hlat_le : r.latest (l ++ pre) ≤ t := by
            by_cases hdn : drops = []
            · rw [hlatNil hdn, hclk]; exact Nat.le_max_right _ _
            · rw [hlatCons hdn, hclk]; omega
          refine ⟨?_, Or.inr hnw_t⟩
          rw [← List.append_assoc, IpLayerTop.latest_append, ev_latest_some_v4 _ t (by rw [htm_e, hts]), hnw_t]; omega
      have hinv' : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q1 := by rw [hs'_eq]; exact hs.inv
      have hinv6' : ReasmV6Inv (hostOf c e4 e6 st.groups4 st.groups6) q1.reasm := by rw [hs.reasm_eq]; exact atSt.v6_entries
      cases a with
      | Held | Refused _ => exact False.elim hs.up
      | Done =>
        have hupE : ipEvolvedUp c₀ evE = [] := by
          rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hs.up
        have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer .Done) := by
          rw [← List.append_assoc] at hrun1 ⊢
          exact ipEvolved_kept_snoc (runs_init_of_ctor hrun1) hkeptPre
            (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            (by rw [habvE]; simp [tookAbove, answer]) (by rw [hupE]; exact .nil) (by rw [hdwnE]; exact .nil)
        obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s') (st' := { st with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6' hkept1 hnow1.1 hAt1 hnow1.2
        exact ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), (fun _ h0 => by cases h0)⟩
      | Up u =>
        obtain ⟨u', hup_ev, hru, htr⟩ := hs.up
        have hupE : ipEvolvedUp c₀ evE = [u'] := by
          rw [ipEvolvedUp_eq_whole c₀ (.fixed (hostOf c e4 e6 st.groups4 st.groups6)) ev _ hevE_form]; exact hup_ev
        have hkept1 : Kept r RfcFormIpReading.ipReading (l ++ (pre ++ [evE])) (h ++ .below (.Packet (.Ipv4 p link)) :: Machines.Calls.answer (.Up u)) := by
          rw [← List.append_assoc] at hrun1 ⊢
          exact ipEvolved_kept_snoc (runs_init_of_ctor hrun1) hkeptPre
            (by rw [hbelE]; simp [tookBelow, answer, RfcFormIpReading.ipReading, ipWire_eq_ev, ipCastOf_eq_ev])
            (by rw [habvE]; simp [tookAbove, answer])
            (by rw [hupE]; exact .cons (readUp4_to_reading u u' hru) .nil)
            (by rw [hdwnE]; exact .nil)
        obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s') (st' := { st with q := q1 })
          atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
          atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrun1 hinv' hinv6' hkept1 hnow1.1 hAt1 hnow1.2
        have hupward : ∃ up, u = .Upward up := by cases hu : u with | Upward up => exact ⟨up, rfl⟩ | ProbeDue _ _ => rw [hu] at hru; exact False.elim hru
        have herr_now : ∀ pr er, u = .Upward (.Error pr er) → min now.val (U64.max - 1) ≤ s'.host.now.val := by
          intro pr er hu; rw [hu] at hru
          rcases hs.time with ⟨htn, _, hsg, _, _⟩ | ⟨_, hnw⟩
          · subst hsg; exact (v4_deliver_untimed_no_error hs.step htn hs.below hup_ev hru).elim
          · rw [hs'_eq]; dsimp only; rw [hnw]; have := callNow_val now; omega
        refine ⟨es', (fun _ => ⟨c, e4, e6, r4, r6, st'', atSt'⟩), hAt', hOn', (fun h0 => by cases h0), fun x hx why hbu => ?_⟩
        injection hx with hx; subst hx
        exact ipEvolvedRel_refused_v4 (plain4 := plain4) now u atSt' (fun pr d hu => ⟨by have := (htr pr d hu).1; omega, (htr pr d hu).2⟩) herr_now hupward why hbu
    · -- Subcase 3b: Control-only bailout (`V4DeliverLeftOwedEvolved`)
      right
      have hinv' : IpEvolvedInv c e4 e6 r4 r6 st.groups4 st.groups6 s' q0 := by rw [hs'_eq]; exact hl.inv
      have hkeptOff : Kept r RfcFormIpReading.ipReading (l ++ pre) (h ++ [.offered (.Packet (.Ipv4 p link))]) :=
        ipEvolved_kept_offered (.Packet (.Ipv4 p link)) hkeptPre
      have hnow_aged : r.latest (l ++ pre) ≤ s'.host.now.val ∧
          ((q0.aged = s'.host.now.val ∧ s'.host.now.val = r.latest (l ++ pre)) ∨ s'.host.now.val = t) := by
        by_cases hdn : drops = []
        · have hh' := hl.none_dropped hdn
          have hqag : q0.aged = st.q.aged := by conv_lhs => rw [hq0_eq]
          have hsn : s'.host.now.val = s0.host.now.val := by rw [hs'_eq]; simp [hh']
          rw [hsn]
          exact ⟨by rw [hlatNil hdn]; exact hs0_le, hsync0 hqag (hlatNil hdn)⟩
        · have hnw := hl.now_ticked hdn
          have hnw_t : s'.host.now.val = t := by rw [hs'_eq]; dsimp only; rw [hnw, ht0]; simp [callNow_val]
          exact ⟨by rw [hlatCons hdn, hnw_t, hclk]; omega, Or.inr hnw_t⟩
      obtain ⟨es', st'', atSt', hAt', hOn', -, -⟩ := ipEvolved_close_le (s' := s') (st' := { st with q := q0 })
        atSt.runsInit (fun k r0 hm _ => atSt.inv.sound k r0 hm)
        atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq hrunPre hinv' hinv6_0 hkeptOff hnow_aged.1 hAtPre hnow_aged.2
      exact ⟨hl.arrival_done,
        ip_owes_of_fits_evolved (plain4 := plain4) atSt.inv atSt.v6_entries hunf hmtu0 hns htie now (hleft0 hl.left_owed),
        es', controlOnly_of_evolvedAt atSt' (hl.control (castOf link)), ⟨c, e4, e6, r4, r6, st'', atSt'⟩, hAt', hOn'⟩

end EvolvedArriveV4


end StackGlue.Poll
