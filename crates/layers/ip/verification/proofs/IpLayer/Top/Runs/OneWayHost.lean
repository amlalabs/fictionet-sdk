import IpLayer.Top.Runs.OneWay
import IpLayer.Top.Runs.Places4
import LayerIpAcceptance.Runs.Form

/-! # The running host owes the fragments of one datagram one way

A path has one first hop at a time (`firstHopAt_one`), since the host has one default gateway of each family. So each later fragment
among the messages the host of the RFC rules owes goes the way of the one before it, after every step (`oneWay_step`). -/

open Aeneas.Std fictionet_layer_ip IpLayerHost IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

variable {c₀ : Config} {pick : RoutePick} {asked : Clauses} {st st' : IpHost} {f g : StackBoundary.Frame}

/-- A path has one first hop. -/
theorem firstHopAt_one {t : Nat} (k : PathKey) (a b : List UInt8) (one : st.FirstHopAt c₀ pick t k a)
    (two : st.FirstHopAt c₀ pick t k b) :
    a = b := by
  have single : ∀ x ∈ defaultGateways (st.hostOn c₀ pick t k) k.ipv6, ∀ y ∈ defaultGateways (st.hostOn c₀ pick t k) k.ipv6,
      x = y := by
    unfold defaultGateways
    simp only [IpHost.hostOn, hostConfigTaking, IpHost.hostRouting, hostConfigWithStatic]
    cases k.ipv6 with
    | true => cases st.router6 pick t k.destination <;>
        simp [IpEvolvedState.hostConfig, Hosts.now, IpEvolvedState.hosts, hostsOfConfig, RfcFormIpReading.ipHostAt]; grind
    | false => cases st.router4 pick t k.destination <;>
        simp [IpEvolvedState.hostConfig, Hosts.now, IpEvolvedState.hosts, hostsOfConfig, RfcFormIpReading.ipHostAt]; grind
  unfold IpHost.FirstHopAt at one two
  cases one <;> cases two <;> grind

/-- What the host says of a source, it says of every message of the way. -/
theorem sourceKept_way {t : Nat} (way : wayOf f = wayOf g) : st.SourceKept c₀ pick t f ↔ st.SourceKept c₀ pick t g := by
  have reads (f : StackBoundary.Frame) : st.SourceKept c₀ pick t f ↔ if (wayOf f).1.ipv6 then
      st.SendsFrom6 c₀ pick t (wayOf f).1.source ∨ ((wayOf f).1.source = List.replicate 16 0 ∧
        (wayOf f).1.destination = ([255, 2] : List UInt8) ++ List.replicate 13 0 ++ [22])
      else st.SendsFrom4 c₀ pick t (wayOf f).1.source ∨ ((wayOf f).1.source = List.replicate 4 0 ∧ (wayOf f).2 = 2) := by
    unfold IpHost.SourceKept wayOf frameKey
    split <;> simp [Whole.key6, Whole.key4]
  rw [reads, reads, way]

/-- What the clock leaves of the messages owed. -/
theorem ClockMoved.owed {now : Nat} (moved : ClockMoved c₀ pick st now st') (sizes : st.picked.length = st.q.owed.length) :
    open Classical in st'.q.owed = st.q.owed.filter fun f => decide (st.SourceKept c₀ pick st'.clock f) := by
  subst moved
  conv_rhs => rw [← List.map_fst_zip (l₁ := st.q.owed) (l₂ := st.picked) sizes.ge]
  simp [List.filter_map, Function.comp_def]

theorem ClockMoved.oneWay {now : Nat} (moved : ClockMoved c₀ pick st now st') (sizes : st.picked.length = st.q.owed.length)
    (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  classical
  rw [moved.owed sizes]
  exact (way.filter fun f g path _ => by simp [sourceKept_way path]).1

/-- What the check does with one message. -/
private def Checked (c₀ : Config) (pick : RoutePick) (st : IpHost) (which : Bool → Bool) (begun : Bool) (f : StackBoundary.Frame)
    (o : Option StackBoundary.Frame) : Prop :=
  let Hop := OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f)) begun f
  if which (frameKey f).ipv6 then
    (∃ hop, st.SourceKept c₀ pick st.clock f ∧ Hop hop ∧ o = some { f with nextHop := hop }) ∨
      ((¬ st.SourceKept c₀ pick st.clock f ∨ ¬ ∃ hop, Hop hop) ∧ o = none)
  else o = some f

private theorem Rechecked.thins {which : Bool → Bool} {begun : Bool} {owed owed' : List StackBoundary.Frame}
    {picked picked' : List (Option Nat)}
    (checked : Rechecked c₀ pick st which begun owed picked owed' picked') : Thins (Checked c₀ pick st which begun) owed owed' := by
  induction checked with
  | nil => exact .nil
  | other not _ ih => exact .keep (by simp [Checked, not]) rfl ih
  | goes is source hops _ ih => exact .keep (by rw [Checked, ite_eq_left is]; exact .inl ⟨_, source, hops, rfl⟩) rfl ih
  | ends is gone _ ih => exact .drop (by rw [Checked, ite_eq_left is]; exact .inr ⟨gone, rfl⟩) ih

private theorem checked_together {which : Bool → Bool} (begun : Bool) : Together (Checked c₀ pick st which begun) := by
  intro f g a b path hop one two
  have key : frameKey g = frameKey f := congrArg Prod.fst path
  unfold Checked at one two
  rw [key] at two
  split at one
  · rename_i is
    rw [ite_eq_left is] at two
    have source := sourceKept_way (c₀ := c₀) (pick := pick) (st := st) (t := st.clock) path
    have same (h : List UInt8) : OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f)) begun g h ↔
        OwedHop (st.hostConfig c₀) (st.FirstHopAt c₀ pick st.clock (frameKey f)) begun f h := by
      unfold OwedHop
      rw [key, hop]
    simp only [same, source] at two
    obtain ⟨x, kept, go, rfl⟩ | ⟨gone, rfl⟩ := one <;> obtain ⟨y, kept', go', rfl⟩ | ⟨gone', rfl⟩ := two
    · refine congrArg some ?_
      cases begun with
      | true => exact go.1.trans go'.1.symm
      | false => exact firstHopAt_one _ _ _ go go'
    · exact (gone'.elim (· kept) (· ⟨_, go⟩)).elim
    · exact (gone.elim (· kept') (· ⟨_, go'⟩)).elim
    · rfl
  · rw [ite_eq_right (by assumption)] at two
    subst one two
    exact congrArg some hop.symm

theorem RecheckedAll.oneWay {which : Bool → Bool} {owed owed' : List StackBoundary.Frame} {picked picked' : List (Option Nat)}
    (checked : RecheckedAll c₀ pick st which owed picked owed' picked') (way : OneWay owed) : OneWay owed' := by
  obtain ⟨_, _, _, _, front, behind, rfl, -⟩ := checked
  exact way.each (checked_together true) (checked_together false) front.thins behind.thins

/-- Messages owed now, found their hop now, go one way when they are one reply. -/
private theorem Owes.oneWay {new : List StackBoundary.Frame} (owes : Owes c₀ pick st st' new) (reply : Reply4 new ∨ Reply6 new)
    (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  obtain ⟨queue, -, each⟩ := owes
  rw [queue]
  exact way.append (.reply reply firstHopAt_one fun f inside => (each f inside).2) (reply.elim Reply4.first Reply6.first)

/-- An event about a path puts what it owes behind the messages owed. -/
private theorem owes_behind {wide cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {e : Ev} {k : PathKey}
    (path : e.path = some k)
    (step : TakenStep wide cfg ch q e q') : ∃ old, old.length = q.owed.length ∧ q'.owed = old ++ e.owes := by
  cases error : hasTakenRule e with
  | true => exact ⟨_, rfl, takenStep_error_owed error step⟩
  | false =>
    have step := takenStep_plain error step
    cases e with
    | reject6 | handBack6 | completeReasmReject6 => cases error
    | icmp4 =>
      obtain ⟨-, -, -, _, _, -, ⟨_, rfl, each⟩, rfl⟩ := step
      exact ⟨_, by rw [List.length_append, ← each.length_eq, ← List.length_append, List.takeWhile_append_dropWhile], rfl⟩
    | completeReasmIcmp4 =>
      obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, _, _, -, ⟨_, rfl, each⟩, rfl⟩ := step
      exact ⟨_, by rw [List.length_append, ← each.length_eq, ← List.length_append, List.takeWhile_append_dropWhile], rfl⟩
    | _ => first | (cases path; done) | (simp only [Whole.Step, Queued6] at step; grind [Ev.owes, State.owe])

private theorem EventStep.oneWay {e : Whole.Ev} {routes : List RouteEntry} (step : EventStep c₀ pick st e routes st')
    (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  obtain ⟨-, ordinary, -, k, q', new, _, _, path, rule, rfl, owes⟩ := step
  obtain ⟨_, one, rfl⟩ | ⟨rfl, back⟩ := rule
  · obtain ⟨old, long, behind⟩ := owes_behind path one
    obtain ⟨-, rfl⟩ := List.append_inj (owes.1.symm.trans behind) long.symm
    exact owes.oneWay (takenStep_reply one ordinary) way
  · exact way

/-- One of the other events takes messages away, or none. -/
private theorem OtherStep.oneWay {e : Whole.Ev} (step : OtherStep c₀ st e st') (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  obtain ⟨settings, ordinary, _, none_, may, q', step, rfl⟩ := step
  cases e with
  | outTooBig =>
    obtain ⟨_, queue, _, _, rfl⟩ := step
    rw [queue] at way
    exact List.IsChain.suffix way ((List.dropWhile_suffix _).trans (List.suffix_cons ..))
  | linkUnreachable hop =>
    obtain ⟨-, _, -, rfl⟩ := step
    exact (way.filter fun f g _ same => by rw [same]).1
  | linkMtu | linkAddress | setGateway4 => exact absurd trivial ordinary
  | setLoopback | setReassemblyTimeout => exact absurd trivial settings
  | out | outUnsent | expireReasm4 | setAnyIp | setAcquiring4 => exact may.elim
  | refused => exact step.elim
  | _ =>
    first
    | (cases none_; done)
    | (simp only [Whole.Step, Whole.Aged] at step; grind)

private theorem PathStep.oneWay {e : Whole.Ev} (step : PathStep asked c₀ pick st e st') (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  obtain ⟨_, _, _, ⟨step, _⟩ | ⟨_, _, q', _, mended, rfl⟩⟩ := step
  · exact step.oneWay way
  · have same : q'.owed = st.q.owed := by
      cases e with
      | recv6 _ _ out | completeReasm6 _ _ _ out =>
        cases out <;> first | exact mended.elim | (obtain ⟨rfl, _⟩ := mended; rfl)
      | icmp6 => obtain ⟨rfl, -⟩ := mended; rfl
      | reject6 => obtain ⟨rfl, -⟩ := mended; rfl
      | _ => exact mended.elim
    exact same ▸ way

/-- A message that the memory refused is not owed. -/
private theorem Loses.oneWay {lost : Lost} {no : Machines.Storage.Refusal} (loses : Loses asked c₀ pick st no lost st')
    (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  cases lost with
  | completed => obtain ⟨⟨_, -, went⟩, -⟩ := loses; exact went.oneWay way
  | answer | ended => obtain ⟨-, -, -, rfl⟩ := loses; exact way
  | handedBack => obtain ⟨-, -, -, -, rfl⟩ := loses; exact way

/-- A Redirect moves the messages of its paths to another hop, and no octet changes. -/
theorem redirectMoves_bytes {old : List RouteEntry} {k : PathKey} {gateway : List UInt8}
    {before after : StackBoundary.Frame × Option Nat} (moves : RedirectMoves c₀ pick st old k gateway before after) :
    after.1.bytes = before.1.bytes := by
  unfold RedirectMoves at moves
  dsimp only at moves
  split at moves
  · rw [moves]
  · split at moves
    · rcases moves with ⟨_, _, moves⟩ | ⟨_, moves⟩ <;> rw [moves]
    · rw [moves]

/-- What a Redirect does with one message. -/
private def Moved (c₀ : Config) (pick : RoutePick) (st : IpHost) (old : List RouteEntry) (k : PathKey) (gateway : List UInt8)
    (f : StackBoundary.Frame) (o : Option StackBoundary.Frame) : Prop :=
  ∃ found after, RedirectMoves c₀ pick st old k gateway (f, found) after ∧ o = some after.1

private theorem redirect_thins {old : List RouteEntry} {k : PathKey} {gateway : List UInt8}
    {places moved : List (StackBoundary.Frame × Option Nat)}
    (moves : List.Forall₂ (RedirectMoves c₀ pick st old k gateway) places moved) :
    Thins (Moved c₀ pick st old k gateway) (places.map Prod.fst) (moved.map Prod.fst) := by
  induction moves with
  | nil => exact .nil
  | cons one _ ih => exact .keep ⟨_, _, one, rfl⟩ (redirectMoves_bytes one) ih

private theorem redirect_together {old : List RouteEntry} {k : PathKey} {gateway : List UInt8} : Together
    (Moved c₀ pick st old k gateway) := by
  rintro f g _ _ path hop ⟨_, _, one, rfl⟩ ⟨_, _, two, rfl⟩
  have key : frameKey g = frameKey f := congrArg Prod.fst path
  unfold RedirectMoves at one two
  simp only [key] at one two
  refine congrArg some ?_
  split at one
  · rw [ite_eq_left (by assumption)] at two
    rw [one, two]
  · rw [ite_eq_right (by assumption)] at two
    split at one
    · rw [ite_eq_left (by assumption)] at two
      obtain ⟨_, first, rfl⟩ | ⟨none_, rfl⟩ := one <;> obtain ⟨_, first', rfl⟩ | ⟨none', rfl⟩ := two
      · exact firstHopAt_one _ _ _ first first'
      · exact (none' ⟨_, first⟩).elim
      · exact (none_ ⟨_, first'⟩).elim
      · exact hop.symm
    · rw [ite_eq_right (by assumption)] at two
      rw [one, two]
      exact hop.symm

/-- A Redirect moves the messages of one way alike. -/
private theorem RedirectTook.oneWay {p : List UInt8} {link : StackBoundary.LinkCast} {k : PathKey} {gateway : List UInt8}
    (took : RedirectTook c₀ pick st p link k gateway st') (sizes : st.picked.length = st.q.owed.length) (way : OneWay st.q.owed) :
    OneWay st'.q.owed := by
  obtain ⟨-, _, -, moved, moves, rfl⟩ | ⟨-, rfl⟩ := took
  · have split : (st.q.owed.zip st.picked).takeWhile (laterFragment ·.1) ++ (st.q.owed.zip st.picked).dropWhile (laterFragment ·.1)
        = _ :=
      List.takeWhile_append_dropWhile
    have unzip := List.map_fst_zip (l₁ := st.q.owed) (l₂ := st.picked) sizes.ge
    have front : ((st.q.owed.zip st.picked).takeWhile (laterFragment ·.1)).map Prod.fst = st.q.owed.takeWhile laterFragment := by
      conv_rhs => rw [← unzip, List.takeWhile_map]
      rfl
    have behind : ((st.q.owed.zip st.picked).dropWhile (laterFragment ·.1)).map Prod.fst = st.q.owed.dropWhile laterFragment := by
      conv_rhs => rw [← unzip, List.dropWhile_map]
      rfl
    dsimp only
    rw [List.map_append, front]
    refine way.each (S := fun f o => o = some f) ?_ ?_ (Thins.same _) (behind ▸ redirect_thins moves)
    · rintro f g _ _ - hop rfl rfl; exact congrArg some hop.symm
    · exact redirect_together
  · exact way

private theorem Leaves.oneWay {now : Nat} {sent : Bool} (leaves : Leaves c₀ pick st now f sent st') (way : OneWay st.q.owed) :
    OneWay st'.q.owed := by
  obtain ⟨-, rest, _, _, queue, -, -, -, -, -, -, -, _, -, rfl⟩ := leaves
  rw [queue] at way
  refine List.IsChain.suffix way (.trans ?_ (List.suffix_cons ..))
  cases sent
  · exact List.dropWhile_suffix _
  · exact List.suffix_refl _

/-- **Every step of the running host keeps the messages of one datagram on one way.** -/
theorem oneWay_step {e : Event} (step : Step asked c₀ pick st e st') (sizes : st.picked.length = st.q.owed.length)
    (way : OneWay st.q.owed) : OneWay st'.q.owed := by
  cases e with
  | clock => exact ClockMoved.oneWay step sizes way
  | host e =>
    cases e with
    | refused => exact Loses.oneWay step way
    | _ => exact step.elim (·.oneWay way) (·.oneWay way)
  | redirect k =>
    obtain ⟨_, _, _, _, took, rfl⟩ := step
    have kept := took.oneWay sizes way
    cases k <;> exact kept
  | reportLeft | reportUnsent => obtain ⟨-, _, _, -, -, -, -, -, -, rfl⟩ := step; exact way
  | left | leftUnsent => exact Leaves.oneWay step way
  | ends4 =>
    refine (reassemblyEnds4_owes step).oneWay (.inl ?_) way
    obtain ⟨-, _, -, -, -, -, ⟨rfl, -⟩ | ⟨_, -, -, -, -, -, -, _, _, error, carries, -⟩, -⟩ := step
    · exact .inl rfl
    · exact reply_error4 (orig := []) (.inl rfl) carries error
  | reported =>
    obtain ⟨-, ⟨-, rfl⟩ | ⟨_, _, _, -, checked, rfl⟩⟩ := step
    · exact way
    · exact checked.oneWay way
  | sizes6 => obtain ⟨rfl, -⟩ := step; exact way
  | called e =>
    cases e with
    | configure =>
      obtain ⟨-, -, _, moved, _, _, _, -, -, checked, rfl⟩ := step
      exact checked.oneWay (moved.oneWay sizes way)
    | anyIp =>
      obtain ⟨_, _, _, moved, checked, rfl⟩ := step
      exact checked.oneWay (moved.oneWay sizes way)
    | group => obtain ⟨_, _, -, rfl⟩ := step; exact way
    | configureRefused => obtain ⟨-, rfl⟩ := step; exact way
    | timeout => obtain ⟨-, rfl⟩ := step; split <;> exact way
    | loopback | acquiring => subst step; exact way

end IpLayerAcceptance.Runs
