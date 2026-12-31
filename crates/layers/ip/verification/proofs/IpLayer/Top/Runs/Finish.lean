import IpLayer.Lemmas.Queue.SameWay
import IpLayer.Top.Form.RunsBeside
import IpLayer.Top.Runs.Counted4
import IpLayer.Top.Runs.EndOwes4
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.UndrawnEnd4
import RfcFormIpHostOwedFirst

/-! A log of IP's rules with no reassembly overdue can be finished in time, by events that are no
call: the open reassemblies end one after another as each is due, then the reports of groups and the owed messages go. A reassembly that ends
owes a Time Exceeded with Don't Fragment set or none, so no counter of Identifications draws. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

open scoped Classical

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {i : Whole.Ids4}

/-- The events by which IP ends what a log leaves open, with no call and nothing from the link: a
reassembly ends by its timeout, the report of a group goes out, and so does an owed message, or it is dropped when it is
longer than its path carries. No setting, address or route changes by them. -/
def IpNativeRoutedEv.finishes : IpNativeRoutedEv → Bool
  | .orderedExpire4 .. | .evolved (.taken (.expireReasm4 ..) ..) | .evolved (.normal (.expireReasm6 ..))
  | .evolved (.configuredOut ..) | .evolved (.groupOut ..) | .evolved (.normal (.outTooBig ..)) => true
  | _ => false

/-- The messages owed fit the MTU and ask no type of service, and the fragments of one datagram go one way: each can leave in its
turn. -/
structure OwedFits (c₀ : Config) (owed : List StackBoundary.Frame) : Prop where
  wire : ∀ f ∈ owed, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0
  way : Whole.SameWay owed

theorem OwedFits.nil {c₀ : Config} : OwedFits c₀ [] := ⟨nofun, .nil⟩

/-- One more message may stand behind them. -/
private theorem OwedFits.more {owed : List StackBoundary.Frame} {f : StackBoundary.Frame} (fits : OwedFits c₀ owed)
    (wire : f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0) (first : Whole.FirstWhole [f]) : OwedFits c₀ (owed ++ [f]) :=
  ⟨fun g inside => (List.mem_append.mp inside).elim (fits.wire g) fun new => List.mem_singleton.mp new ▸ wire,
    fits.way.append_whole (by simpa [Whole.FirstWhole] using first)⟩

/-- A list that is not empty has an entry that is due first. -/
private theorem min_deadline_entry (due : Key × Reassembly → Nat) :
    ∀ (l : List (Key × Reassembly)), l ≠ [] →
      ∃ e ∈ l, ∀ x ∈ l, due e ≤ due x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, by simp, fun x hx => by simp at hx; subst hx; exact le_refl _⟩
  | a :: b :: rest, _ => by
    obtain ⟨m, hm, hmin⟩ := min_deadline_entry due (b :: rest) (by simp)
    by_cases hle : due a ≤ due m
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact le_refl _
      · exact le_trans hle (hmin x hx')
    · refine ⟨m, List.mem_cons_of_mem _ hm, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact hmin x hx'

/-- Messages that draw nothing leave the counters. -/
private theorem undrawn_ids {st : IpEvolvedState} {owe : List StackBoundary.Frame} (undrawn : Undrawn4 owe) :
    IpLayerId4.IdsOwe c₀ st.q.owed i owe i :=
  ⟨le_rfl, rfl, .inl ⟨rfl, undrawn⟩⟩

private theorem drain_routed_reasm (floor : 68 ≤ c₀.mtu.val) :
    ∀ (n : Nat) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (t : Nat),
      st.q.reasm.length = n →
      RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      st.q.held = none →
      OwedFits c₀ st.q.owed →
      (∀ e ∈ st.q.reasm, t ≤ e.2.deadline) →
      ∃ ext st' T, t ≤ T ∧
        RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i (l ++ ext) st' ∧
        RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
        st'.q.reasm = [] ∧ st'.q.held = none ∧
        OwedFits c₀ st'.q.owed ∧
        st'.due = st.due ∧ st'.addrs4 = st.addrs4 ∧ st'.q.six = st.q.six := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l st t hlen hrun hlog hheld howed hdl
    by_cases hnil : st.q.reasm = []
    · exact ⟨[], st, t, le_refl _, by simpa using hrun, by simpa using hlog,
        fun _ h => by simp at h, fun _ h => by simp at h, hnil, hheld, howed, rfl, rfl, rfl⟩
    · obtain ⟨⟨k, r⟩, hmem, hmin⟩ := min_deadline_entry (fun e => e.2.deadline) st.q.reasm hnil
      set d := r.deadline with hd
      have htd : t ≤ d := hdl (k, r) hmem
      have hunf : ∀ e ∈ st.q.reasm, ¬ ∃ m z, Finished e.2 m z := fun e he ⟨m, z, hf⟩ => by
        have := (ipNativeRoutedRuns_specInv hrun.runsAny).2 e.1 e.2 m z he hf
        rw [hheld] at this; simp at this
      have hno : ¬ st.q.Overdue d := fun ⟨k1, r1, hm1, _, hl1⟩ => by
        have hle1 : d ≤ r1.deadline := hmin (k1, r1) hm1; omega
      have hstepEx : ∃ ev st1,
          IpNativeRoutedStep c₀ st ev st1 ∧ RoutedIds c₀ st i ev st1 i ∧
          ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧ ev.finishes = true) ∧
          ipNativeRoutedTime c₀ ev = some d ∧
          st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)) ∧
          st1.q.held = none ∧ OwedFits c₀ st1.q.owed ∧
          st1.due = st.due ∧ st1.addrs4 = st.addrs4 ∧ st1.q.six = st.q.six := by
        cases hk : k with
        | v6 s dst id =>
          have hStep6 : Whole.Step (st.hostConfig c₀) ipChoices st.q
              (.expireReasm6 d k none)
              { st.q with reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k)),
                          held := if st.q.held = some k then none else st.q.held } :=
            ⟨r, hmem, ⟨s, dst, id, hk⟩, le_refl _, hunf (k, r) hmem, trivial, by simp [Whole.State.owe]⟩
          exact ⟨.evolved (.normal (.expireReasm6 d k none)), _,
            ⟨(IpEvolvedStep.normal (by exact fun no => no) _ (by intro h; cases h) hStep6), IpEvolvedEv.noEnd4 rfl⟩,
            .still (by rfl),
            ⟨⟨rfl, rfl⟩, rfl⟩, rfl, by simp [hk], by simp [hheld], howed, rfl, rfl, rfl⟩
        | v4 s dst pr id =>
          have silent (quiet : r.zero = none ∨ r.abandoned = true ∨
              ∃ z, r.zero = some z ∧ st.QuietEnd4 c₀ d z) : ∃ ev st1,
              IpNativeRoutedStep c₀ st ev st1 ∧ RoutedIds c₀ st i ev st1 i ∧
              ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧ ev.finishes = true) ∧
              ipNativeRoutedTime c₀ ev = some d ∧ st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)) ∧
              st1.q.held = none ∧ OwedFits c₀ st1.q.owed ∧
              st1.due = st.due ∧ st1.addrs4 = st.addrs4 ∧ st1.q.six = st.q.six :=
            ⟨.orderedExpire4 d k [], _,
              ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem, Or.inl ⟨rfl, quiet⟩, rfl⟩,
              undrawn_ids (fun _ none_ => by cases none_),
              ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, by simp [hheld], by simpa using howed, rfl, rfl, rfl⟩
          rw [← hk]
          cases hz : r.zero with
          | none => exact silent (Or.inl hz)
          | some z =>
          cases hab : r.abandoned with
          | true => exact silent (Or.inr (Or.inl hab))
          | false =>
          by_cases taken : ∃ at_ : U64, at_.val = d ∧ (st.takenFor4 at_ z.invoking).v4.isSome = true
          · obtain ⟨at_, isD, taken⟩ := taken
            by_cases reply : ∃ fs, TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 at_ z.invoking)
                (selectRoute4 st.tried4 (wireSource4 z.invoking) at_) z fs
            · obtain ⟨_, reply⟩ := reply
              obtain ⟨g, undrawn, reply⟩ := reply.undrawn floor
              refine ⟨_, _, expire4_owes_step hmem ⟨s, dst, pr, id, hk⟩ (by omega) (hunf (k, r) hmem)
                hz hab taken reply, undrawn_ids undrawn, ⟨⟨rfl, rfl⟩, rfl⟩, congrArg some isD, rfl,
                by simp [hheld], ?_, rfl, rfl, rfl⟩
              obtain ⟨-, -, _, _, _, error, cut, carries, sizes⟩ := reply
              have size := sizes g List.mem_cons_self
              exact howed.more ⟨size.1, size.2.1⟩ (Whole.reply_error4 cut carries error).first
            · exact silent (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inl ⟨at_, isD, taken, reply⟩)⟩))
          · have free : ∀ at_ : U64, at_.val = d → (st.takenFor4 at_ z.invoking).v4 = none := fun at_ isD =>
              Option.not_isSome_iff_eq_none.mp fun some_ => taken ⟨at_, isD, some_⟩
            cases hloc : (st.hostConfig c₀).local4 (destination4 z.header) with
            | false => exact silent (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr ⟨free, Or.inl hloc⟩)⟩))
            | true =>
              by_cases reply : ∃ fs, OrderedExpire4ReplyOk c₀ (st.hostConfig c₀) st.tried4 st.routes6 st.q.paths d z fs
              · obtain ⟨_, reply⟩ := reply
                obtain ⟨g, undrawn, reply⟩ := reply.undrawn floor
                refine ⟨.orderedExpire4 d k [g], _,
                  ⟨r, hmem, ⟨s, dst, pr, id, hk⟩, le_refl _, hunf (k, r) hmem,
                    Or.inr ⟨z, hz, hab, hloc, reply⟩, rfl⟩, undrawn_ids undrawn,
                  ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, by simp [hheld], ?_, rfl, rfl, rfl⟩
                obtain ⟨-, -, _, _, _, error, cut, carries, sizes⟩ := reply
                have size := sizes g List.mem_cons_self
                exact howed.more ⟨size.1, size.2.1⟩ (Whole.reply_error4 cut carries error).first
              · exact silent (Or.inr (Or.inr ⟨z, hz, Or.inr (Or.inr ⟨free, Or.inr reply⟩)⟩))
      obtain ⟨ev, st1, hst1, ids1, hown1, htm1, hre1, hhe1, how1, due1, addrs1, six1⟩ := hstepEx
      have hrun1 := hrun.snoc hst1 ids1
      have hlog1 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
        ipNativeRouted_onTimeLog_snoc hlog hrun.runsAny
          (fun te hte => by rw [htm1, Option.some.injEq] at hte; subst hte; exact hno)
      have hlt : st1.q.reasm.length < n := by
        rw [← hlen, hre1]; exact List.length_filter_lt_length_iff_exists.mpr ⟨(k, r), hmem, by simp⟩
      obtain ⟨ext2, st', T, hdT, hrun2, hlog2, hown2, hfrom2, hre2, hhe2, how2, due2, addrs2, six2⟩ :=
        ih st1.q.reasm.length hlt (l ++ [ev]) st1 d rfl hrun1 hlog1 hhe1 how1
          (fun e he => by rw [hre1] at he; exact hmin e (List.mem_filter.mp he).1)
      refine ⟨ev :: ext2, st', T, le_trans htd hdT,
        by simpa [List.append_assoc] using hrun2, by simpa [List.append_assoc] using hlog2, ?_, ?_, hre2, hhe2, how2, due2.trans due1, addrs2.trans addrs1,
        six2.trans six1⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hown1; exact hown2 x hx'
      · intro x hx tx htx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time x = some d from htm1, Option.some.injEq] at htx; omega
        · exact le_trans htd (hfrom2 x hx' tx htx)

/-- The reports of groups still due can be made, and the link carries them. -/
def IpEvolvedState.ReportsGo (c₀ : Config) (st : IpEvolvedState) : Prop :=
  ∃ addrs6 : List Cidr6, st.q.six.held = addrs6.map cidr6Of ∧
    ∀ call ∈ st.due, (call.frameFrom st.addrs4 addrs6).bytes.length ≤ c₀.mtu.val

private theorem drain_routed_due :
    ∀ (due : List MulticastCall) (i : Whole.Ids4) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (T : Nat),
      st.due = due → st.ReportsGo c₀ → st.q.reasm = [] → st.q.held = none →
      RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st → i.now ≤ T →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      ∃ ext st' i',
        RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i' (l ++ ext) st' ∧ i'.now ≤ T ∧
        RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From T ext ∧
        st'.due = [] ∧ st'.q.owed = st.q.owed ∧ st'.q.reasm = [] ∧ st'.q.held = none := by
  intro due
  induction due with
  | nil =>
    intro i l st T none_ _ open_ held run early onTime
    exact ⟨[], st, i, by simpa using run, early, by simpa using onTime, fun _ no => (by cases no), fun _ no => (by cases no),
      none_, rfl, open_, held⟩
  | cons call rest ih =>
    intro i l st T first ⟨addrs6, six, fits⟩ open_ held run early onTime
    let report := call.frameFrom st.addrs4 addrs6
    have step : IpNativeRoutedStep c₀ st (.evolved (.groupOut T call report)) _ :=
      ⟨⟨rest, ⟨first, addrs6, six, rfl⟩, fits call (first ▸ .head _), rfl⟩, IpEvolvedEv.noEnd4 rfl⟩
    have onTime₁ := ipNativeRouted_onTimeLog_snoc onTime run.runsAny (e := .evolved (.groupOut T call report))
      fun _ _ ⟨_, _, inside, _⟩ => by rw [open_] at inside; cases inside
    have run₁ := run.snoc (i' := { i with now := T }) step ⟨⟨early, rfl, rfl⟩, rfl, lt_max_of_lt_left (show 0 < 120000 by decide)⟩
    have next := fun left reports open_ held => ih _ _ _ T left reports open_ held run₁ le_rfl onTime₁
    obtain ⟨ext, st', i', run', early', onTime', own, from_, none_, owed, open', held'⟩ :=
      next rfl ⟨addrs6, six, fun other inside => fits other (first ▸ .tail _ inside)⟩ open_ held
    rw [List.append_assoc] at run' onTime'
    refine ⟨_ :: ext, st', i', run', early', onTime', List.forall_mem_cons.mpr ⟨⟨⟨rfl, rfl⟩, rfl⟩, own⟩,
      List.forall_mem_cons.mpr ⟨fun t is => ?_, from_⟩, none_, owed, open', held'⟩
    exact (Option.some.inj is).le

private theorem drain_routed_owed :
    ∀ (fs : List StackBoundary.Frame) (i : Whole.Ids4) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (T : Nat),
      st.q.owed = fs → st.q.reasm = [] → st.q.held = none → st.due = [] →
      OwedFits c₀ fs →
      RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st → i.now ≤ T →
      RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l →
      ∃ ext st' i',
        RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i' (l ++ ext) st' ∧
        RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ ext) ∧
        (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
        (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From T ext ∧
        st'.q.owed = [] ∧ st'.q.reasm = [] ∧ st'.q.held = none ∧ st'.due = [] := by
  intro fs
  induction size : fs.length using Nat.strong_induction_on generalizing fs with
  | _ _ ih =>
  cases fs with
  | nil =>
    intro i l st T how hre hhe hdue _ hrun _ hlog
    exact ⟨[], st, i, by simpa using hrun, by simpa using hlog,
      fun _ h => by simp at h, fun _ h => by simp at h, how, hre, hhe, hdue⟩
  | cons f rest =>
    intro i l st T hcons hre hhe hdue hwire hrun early hlog
    set cfg := st.hostConfig c₀
    set is6 := decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6)
    have hfW := hwire.wire f List.mem_cons_self
    have hstepEx : ∃ ev st1 i1 left, left <:+ rest ∧
        IpNativeRoutedStep c₀ st ev st1 ∧ RoutedIds c₀ st i ev st1 i1 ∧ i1.now ≤ T ∧
        ((ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own ev ∧ ev.finishes = true) ∧
        ipNativeRoutedTime c₀ ev = some T ∧
        st1.q.owed = left ∧ st1.q.reasm = [] ∧ st1.q.held = none ∧ st1.due = [] := by
      by_cases hBig : is6 = true ∧
          min (st.q.cfg6 cfg).mtu6 (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) <
            f.bytes.length
      · exact ⟨.evolved (.normal (.outTooBig T f)), _, i, _, List.dropWhile_suffix _,
          ⟨(IpEvolvedStep.normal id _ (by intro h; cases h) ⟨rest, hcons, hBig.1, hBig.2, rfl⟩), IpEvolvedEv.noEnd4 rfl⟩,
          .still (by rfl), early,
          ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, hre, hhe, hdue⟩
      · refine ⟨.evolved (.configuredOut T f), _, ⟨i.counters, max i.left (T + (st.hostConfig c₀).mdl), T⟩, rest, List.suffix_rfl,
          ⟨⟨rest, hcons, hfW.1, hfW.2, hcons ▸ hwire.way, fun h6 => ?_, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩,
          ⟨early, rfl, le_max_left _ _, fun t life d sent => ?_⟩, le_rfl, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, hre, hhe, hdue⟩
        · have hle : f.bytes.length ≤ min (st.q.cfg6 cfg).mtu6
              (st.q.paths.sendLimit (st.q.cfg6 cfg) (Whole.key6 f.bytes)) := by
            by_contra hlt; exact hBig ⟨h6, by omega⟩
          exact ⟨le_trans hle (Nat.min_le_left _ _), le_trans hle (Nat.min_le_right _ _)⟩
        · obtain ⟨_, _, same⟩ := List.mem_map.mp sent
          cases same
          exact ⟨rfl, lt_max_of_lt_left (show 0 < 120000 by decide), (Nat.min_le_left _ _).trans (le_max_right _ _)⟩
    obtain ⟨ev, st1, i1, left, behind, hst1, ids1, early1, hown1, htm1, ho1, hr1, hh1, hd1⟩ := hstepEx
    have hrun1 := hrun.snoc hst1 ids1
    have hlog1 : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ (l ++ [ev]) :=
      ipNativeRouted_onTimeLog_snoc hlog hrun.runsAny (fun _ _ ⟨_, _, hm, _⟩ => by rw [hre] at hm; cases hm)
    obtain ⟨ext2, st', i', hrun2, hlog2, hown2, hfrom2, ho2, hr2, hh2, hd2⟩ :=
      ih left.length (by rw [← size]; exact Nat.lt_succ_of_le behind.length_le) left rfl i1 (l ++ [ev]) st1 T ho1 hr1 hh1 hd1
        ⟨fun x hx => hwire.wire x (List.mem_cons_of_mem _ (behind.subset hx)), hwire.way.tail.suffix behind⟩ hrun1 early1 hlog1
    refine ⟨ev :: ext2, st', i', by simpa [List.append_assoc] using hrun2,
      by simpa [List.append_assoc] using hlog2, ?_, ?_, ho2, hr2, hh2, hd2⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact hown1; exact hown2 x hx'
    · intro x hx tx htx
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [show (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).time x = some T from htm1, Option.some.injEq] at htx; omega
      · exact hfrom2 x hx' tx htx

/-- A run that leaves nothing owed, open, held or due, with no reassembly overdue before a timed event, is a finished log. -/
theorem RoutedDrawsRun.finished {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st) (onTime : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (owed : st.q.owed = []) (due : st.due = []) (open_ : st.q.reasm = []) (held : st.q.held = none) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished l :=
  let ⟨a, allowed, _⟩ := run.allowed
  ⟨⟨(st, a), allowed, owed, due, open_, held⟩,
    fun pre e post p t whole before => onTime pre e post p.1 t whole (ipNativeRoutedRfcIds4_allowed before)⟩

/-- With no reassembly overdue at `t`, IP finishes the log from `t` on by the events of `finishes`
alone: with no call, and with every setting as it was. -/
theorem ipNativeRouted_finishes_of_not_overdue {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (floor : 68 ≤ c₀.mtu.val) (hrun : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st)
    (hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hheld : st.q.held = none)
    (howed : OwedFits c₀ st.q.owed) (reports : st.ReportsGo c₀)
    (t : Nat) (hno : ¬ st.q.Overdue t) :
    ∃ ext, (∀ e ∈ ext, (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Own e ∧ e.finishes = true) ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).From t ext ∧
      (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished (l ++ ext) := by
  have hdl : ∀ e ∈ st.q.reasm, t ≤ e.2.deadline := by
    intro ⟨k, r⟩ hmem
    have hunf : ¬ ∃ m z, Finished r m z := fun ⟨m, z, hf⟩ => by
      have := (ipNativeRoutedRuns_specInv hrun.runsAny).2 k r m z hmem hf; rw [hheld] at this; simp at this
    by_contra hlt; apply hno; exact ⟨k, r, hmem, hunf, by exact Nat.lt_of_not_le hlt⟩
  obtain ⟨ext1, st1, T, htT, hrun1, hlog1, hown1, hfrom1, hre1, hhe1, how1, due1, addrs1, six1⟩ :=
    drain_routed_reasm floor st.q.reasm.length l st t rfl hrun hlog hheld howed hdl
  have reports1 : st1.ReportsGo c₀ := by unfold IpEvolvedState.ReportsGo; rwa [due1, addrs1, six1]
  obtain ⟨ext2, st2, _, hrun2, early2, hlog2, hown2, hfrom2, due2, owed2, hre2, hhe2⟩ :=
    drain_routed_due st1.due i (l ++ ext1) st1 (max T i.now) rfl reports1 hre1 hhe1 hrun1 (le_max_right _ _) hlog1
  obtain ⟨ext3, st3, _, hrun3, hlog3, hown3, hfrom3, owed3, hre3, hhe3, due3⟩ :=
    drain_routed_owed st2.q.owed _ (l ++ ext1 ++ ext2) st2 (max T i.now) rfl hre2 hhe2 due2 (owed2 ▸ how1) hrun2 early2 hlog2
  rw [List.append_assoc, List.append_assoc] at hrun3 hlog3
  have late : t ≤ max T i.now := htT.trans (le_max_left _ _)
  refine ⟨ext1 ++ (ext2 ++ ext3), List.forall_mem_append.mpr ⟨hown1, List.forall_mem_append.mpr ⟨hown2, hown3⟩⟩,
    List.forall_mem_append.mpr ⟨hfrom1, List.forall_mem_append.mpr ⟨?_, ?_⟩⟩, hrun3.finished hlog3 owed3 due3 hre3 hhe3⟩
  · exact fun x inside at_ is => late.trans (hfrom2 x inside at_ is)
  · exact fun x inside at_ is => late.trans (hfrom3 x inside at_ is)

/-- In a finished log no reassembly was overdue before a timed event. -/
theorem RoutedOnTimeLog.of_finished {l : List IpNativeRoutedEv}
    (finished : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished l) : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l := by
  obtain ⟨⟨_, run, _⟩, onTime⟩ := finished
  intro pre e post st t whole before timed over
  obtain ⟨p, first⟩ := runs_prefix (whole ▸ run)
  exact onTime pre e post p t whole first timed
    (ipNativeRouted_overdue_runs before (ipNativeRoutedRfcIds4_allowed first) over)

/-- The same in a log that some events finish. -/
theorem RoutedOnTimeLog.of_finishes {l ext : List IpNativeRoutedEv}
    (finished : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Finished (l ++ ext)) : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l :=
  fun pre e post st t whole => RoutedOnTimeLog.of_finished finished pre e (post ++ ext) st t (by simp [whole])

/-- With no reassembly overdue at `t`, the log can be finished from `t` on. -/
theorem ipNativeRouted_recoverable_of_not_overdue {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (floor : 68 ≤ c₀.mtu.val) (hrun : RoutedDrawsRun c₀ e4₀ g4 g6 six₀ ctor i l st)
    (hlog : RoutedOnTimeLog c₀ e4₀ g4 g6 six₀ l)
    (hheld : st.q.held = none)
    (howed : OwedFits c₀ st.q.owed) (reports : st.ReportsGo c₀)
    (t : Nat) (hno : ¬ st.q.Overdue t) :
    (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Recoverable l t :=
  let ⟨ext, own, from_, finished⟩ := ipNativeRouted_finishes_of_not_overdue floor hrun hlog hheld howed reports t hno
  ⟨ext, fun e inside => (own e inside).1, from_, finished⟩

#print axioms ipNativeRouted_finishes_of_not_overdue

end IpLayerTop
