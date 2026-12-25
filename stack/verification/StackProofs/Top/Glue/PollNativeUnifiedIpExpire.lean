import StackProofs.Top.Glue.PollEgressIpClockLeaves
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareStages

/-! # The end of the reassemblies past their deadline, on the unified relation

`Ip.expire` keeps the relation: each reassembly it ends is a silent event at the clock it is given. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- `Ip.expire` at a clock not before IP's own keeps the relation, by quiet events at the clock of the call. -/
theorem ipNativeUnifiedAt_expire
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ s' es st', Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  obtain ⟨hHeld, hRouter, hConfig⟩ := atSt.shadow_config
  have hSpec := ipNativeRoutedRuns_specInv atSt.runsInit
  have open_ : ∀ kr ∈ stSh.q.reasm, ¬ ∃ n z, Finished kr.2 n z := fun kr member ⟨n, z, finished⟩ => by
    have held := hSpec.2 kr.1 kr.2 n z member finished
    have none_ : st.q.held = none := atSt.inv.shadowRouted.heldNone
    rw [none_] at held; simp at held
  obtain ⟨postSh, events, lastSh, ranSh, ended⟩ := expire_routed
    (atSt.inv.shadowRouted.at_ (st := stSh) atSt.v6_entries open_ hConfig (by rw [atSt.cfgBase]) atSt.addrs4Eq
      atSt.routes4Eq atSt.routes6Eq atSt.noStale4 atSt.clean6) now (by rw [callNow_val]; exact hClk)
  obtain ⟨post, run, hSix, hLim, hShadow⟩ := sixLim_transport
    (f := fun ip => Std.bind (Ip.expire (ipMem R MB) ip now) fun next => ok ((), next))
    (fun s0 x lim => by rw [ip_expire_sixLim]; simp only [Std.bind_assoc, Std.bind_ok])
    (rSh := postSh) (a := ()) (by rw [ranSh, Std.bind_ok])
  obtain ⟨post', ran, same_⟩ := Library.bind_ok_inv run
  obtain rfl : post' = post := (Library.ok_pair_inj same_).2
  have timed : ∀ ev ∈ events, ev.PreservesSix := fun ev member =>
    IpNativeRoutedEv.preservesSix_of_time_some (c₀ := c₀) (ended.between ev member).timed
  obtain ⟨hSixLast, suffixReal⟩ := ipNativeRoutedRuns_lift_six timed hHeld hRouter ended.runs
  let last : IpEvolvedState := { lastSh with q := { lastSh.q with six := st.q.six } }
  have samePost : post'.host.now = postSh.host.now := congrArg (·.host.now) hShadow
  have rest {α : Type} (read : IpEvolvedState → α) := congrArg read ended.rest
  obtain ⟨es, final, reached, quiet, -, -, timed, -⟩ := atSt.timed_tail hClk (s3 := post') (st2 := last) (E := events) {
    fitted := SameFitted.of (IpLayerTop.expire_reads StackDriven.ipMem_laws ran)
    six_eq := hSix
    runs_E := ipNativeRouted_runs_append atSt.runs suffixReal
    between := ended.between
    meta_eq := ⟨rest (·.gateway4), rest (·.addrs4), rest (·.routes4), rest (·.routes6), rfl, rest (·.q.paths.routes)⟩
    same := ipNativeRoutedRuns_same suffixReal fun ev member => ⟨_, (ended.between ev member).timed⟩
    aged_nil := fun _ => rest (·.q.aged)
    hostConfig2 := (IpEvolvedState.hostConfig_withSix c₀ lastSh st.q.six
      (hHeld.trans (congrArg Whole.Six.held hSixLast.symm))
      (hRouter.trans (congrArg Whole.Six.defaultRouter hSixLast.symm))).trans ended.at_.host
    inv3 := atSt.inv.of_shadowStep hSix hLim hSixLast (hShadow.symm ▸ ended.native atSt.inv.shadowRouted)
    inv6_2 := ended.at_.stored
    redir_eq := by have kept := ended.redirect; rw [← hShadow] at kept; exact kept
    now_or := by
      rw [samePost]
      exact ended.idle.imp (fun same => congrArg (·.host.now) same.2) (·.2)
    moves_now := fun some_ => samePost.trans (ended.now_eq some_)
    explained := (AccountedRun.lift_six timed hHeld hRouter ended.accounted).2 }
  exact ⟨post', es, final, ran, reached, quiet, timed⟩

/-- `Ip.expire` keeps the relation, and every event it logs is quiet. -/
theorem ipNativeUnifiedRel_expireAt_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpQuietFrom (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h := by
  obtain ⟨⟨c, e4, e6, r4, r6, st, reached⟩, tail⟩ := rel
  obtain ⟨s', es, st', ran, after, quiet, -⟩ := ipNativeUnifiedAt_expire now reached clock
  exact ⟨s', es, ran, .step tail ⟨c, e4, e6, r4, r6, st', after⟩ quiet⟩

theorem ipNativeUnifiedRel_expireAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ s' es, Ip.expire (ipMem R MB) s now = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
  obtain ⟨s', es, ran, after, _⟩ := ipNativeUnifiedRel_expireAt_quiet now ⟨rel, .refl⟩ clock
  exact ⟨s', es, ran, after⟩

/-- The same of a call that returned, with the clock it left and its quiet events, at the clock of the call. -/
theorem ipNativeUnifiedRel_expired
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s s' : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {now : U64}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) (clock : s.host.now.val ≤ callTime now)
    (ran : Ip.expire (ipMem R MB) s now = ok s') :
    ∃ es, IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧ s'.host.now.val ≤ callTime now ∧
      (∀ e ∈ es, IpEvQuiet e) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).clock l now) es := by
  obtain ⟨c, e4, e6, r4, r6, st, reached⟩ := rel
  obtain ⟨_, es, st', again, after, quiet, timed⟩ := ipNativeUnifiedAt_expire now reached clock
  cases Library.ok_inj (again.symm.trans ran)
  exact ⟨es, ⟨c, e4, e6, r4, r6, st', after⟩, (ip_expire_keeps ran clock (Nat.le_refl _)).1, quiet, timed⟩

#print axioms ipNativeUnifiedAt_expire
#print axioms ipNativeUnifiedRel_expireAt_quiet
#print axioms ipNativeUnifiedRel_expireAt

end StackGlue.Poll
