import RfcFormTcpSettle.Form
import TcpLayer.Lemmas.RouteFree

/-! # Which answer belongs to which call

The reading keeps the order of the calls and the order of the answers. No event answers more often than it is called. So in
a step where every call of the program has its answer right behind it (`CallsAnswered`), there is no answer to spare, and
the calls that crossed, each with its answer, are those of the log, one after the other (`calls_in_order`). An event of the
log that takes one call and gives one answer took a call that crossed and gave that call's own answer (`answer_of_call`). -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpHostCall TcpHostAnswer)

set_option autoImplicit false

namespace TcpTop

local notation "Msg" => fictionet_interface_datagrams.IcmpMessage

/-- Every call of the program in `xs` has its answer right behind it, and the program refuses nothing. -/
inductive CallsAnswered : List LayerEvSettle → Prop
  | nil : CallsAnswered []
  | call {q x xs} (rest : CallsAnswered xs) :
      CallsAnswered (.above (.call (.inl q)) :: .up (.answer (.inl x)) :: xs)
  | other {e xs} (called : ∀ q, e ≠ .above (.call (.inl q))) (refused : ∀ why, e ≠ .above (.refusal why))
      (rest : CallsAnswered xs) : CallsAnswered (e :: xs)

/-- The calls of the program that have their answer right behind them, in order. -/
def callsIn : List LayerEvSettle → List ((TcpHostCall × Slice U8) × (TcpHostAnswer × List U8))
  | .above (.call (.inl q)) :: .up (.answer (.inl x)) :: rest => (q, x) :: callsIn rest
  | _ :: rest => callsIn rest
  | [] => []

theorem callsIn_split {xs : List LayerEvSettle} {q x} (inside : (q, x) ∈ callsIn xs) :
    ∃ a b, xs = a ++ .above (.call (.inl q)) :: .up (.answer (.inl x)) :: b := by
  induction xs using callsIn.induct with
  | case1 q' x' rest ih =>
    rcases List.mem_cons.mp inside with is | later
    · cases is; exact ⟨[], rest, rfl⟩
    · obtain ⟨a, b, rfl⟩ := ih later
      exact ⟨_ :: _ :: a, b, rfl⟩
  | case2 e rest not ih =>
    rw [callsIn.eq_2 _ _ not] at inside
    obtain ⟨a, b, rfl⟩ := ih inside
    exact ⟨e :: a, b, rfl⟩
  | case3 => cases inside

private def asked : TcpSettleAbove → Option Above
  | .base ask => some ask
  | _ => none

/-- A report is no answer to a call. -/
def isAnswer : Up → Bool
  | .user _ (.report _) => false
  | _ => true

private def replied : TcpSettleUp → Option Up
  | .base told => some told |>.filter isAnswer
  | _ => none

private def isReply : Told (fictionet_interface_streams.Notice fictionet_interface_streams.tcp.TcpRowReport
    fictionet_interface_streams.tcp.TcpError) TcpSettleAnswer fictionet_interface_datagrams.SendRefusal → Bool
  | .answer (.inl _) | .record (.Refused _) | .answer (.inr (.inr (.Up (.Refused _)))) => true
  | _ => false

private theorem replies_read {ts us} (read : List.Forall₂ tcpReadingWithSettle.up ts us) :
    List.Forall₂ (fun t u => tcpReadingWithSettle.up t (.base u)) (ts.filter isReply) (us.filterMap replied) := by
  induction read with
  | nil => exact .nil
  | @cons t u _ _ read _ ih =>
    suffices (isReply t = true ∧ ∃ u', replied u = some u' ∧ u = .base u') ∨ isReply t = false ∧ replied u = none by
      rcases this with ⟨yes, u', some_, rfl⟩ | ⟨no, none_⟩
      · rw [List.filter_cons_of_pos yes, List.filterMap_cons_some some_]; exact .cons read ih
      · rw [List.filter_cons_of_neg (by simp [no]), List.filterMap_cons_none none_]; exact ih
    cases t with
    | record n =>
      cases u with
      | base u =>
        cases n with
        | Report _ => obtain rfl := read; exact .inr ⟨rfl, rfl⟩
        | Refused _ => obtain ⟨_, _, _, rfl⟩ := read; exact .inl ⟨rfl, _, rfl, rfl⟩
        | Readable _ => cases read
      | _ => cases read
    | answer a =>
      rcases a with ⟨a, _⟩ | _ | ⟨n⟩ | _ | _
      · cases u with
        | base u =>
          cases a with
          | Named _ => obtain rfl := read; exact .inl ⟨rfl, _, rfl, rfl⟩
          | Refused _ => rcases read with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact .inl ⟨rfl, _, rfl, rfl⟩
          | _ => obtain ⟨_, rfl⟩ := read; exact .inl ⟨rfl, _, rfl, rfl⟩
        | _ => cases read
      · cases u <;> first | exact .inr ⟨rfl, rfl⟩ | cases read
      · cases u with
        | base u =>
          cases n with
          | Report _ => obtain rfl := read; exact .inr ⟨rfl, rfl⟩
          | Refused _ => obtain ⟨_, _, _, rfl⟩ := read; exact .inl ⟨rfl, _, rfl, rfl⟩
          | Readable _ => cases read
        | _ => cases read
      all_goals cases u <;> first | exact .inr ⟨rfl, rfl⟩ | cases read
    | never _ => cases u <;> cases read

/-- The calls that crossed are all that the program asked, and each has an answer. -/
private theorem crossed_calls {done xs : List LayerEvSettle} (answered : CallsAnswered xs) :
    (tookAbove tcpReadingWithSettle done xs).filterMap asked = (callsIn xs).map (fun c => tcpReading.above [] (.call c.1)) ∧
      ((callsIn xs).map fun c => Told.answer (.inl c.2)).Sublist ((ups xs).filter isReply) := by
  induction answered generalizing done with
  | nil => exact ⟨rfl, .slnil⟩
  | call _ ih => exact ⟨congrArg (_ :: ·) ih.1, (ih (done := done)).2.cons_cons _⟩
  | @other e xs called refused _ ih =>
    have same : callsIn (e :: xs) = callsIn xs := callsIn.eq_2 _ _ fun q _ _ is _ => called q is
    rw [same]
    refine ⟨?_, (ih (done := done)).2.trans ((List.sublist_cons_self e xs).filterMap _ |>.filter _)⟩
    cases e with
    | above w =>
      cases w with
      | unit rq _ => cases rq
      | request rq => cases rq
      | refusal why => exact (refused why rfl).elim
      | call q =>
        rcases q with q | _ | _
        · exact (called q rfl).elim
        all_goals exact ih.1
    | _ => exact ih.1

/-- Lists that are nowhere longer, and not shorter together, are as long everywhere. -/
private theorem zip_flatMap {A B C : Type} {f : A → List B} {g : A → List C} (le : ∀ a, (g a).length ≤ (f a).length) :
    ∀ l : List A, (l.flatMap f).length ≤ (l.flatMap g).length →
      l.flatMap (fun a => (f a).zip (g a)) = (l.flatMap f).zip (l.flatMap g) ∧ ∀ a ∈ l, (f a).length = (g a).length
  | [], _ => ⟨rfl, nofun⟩
  | a :: l, all => by
    have rest : (l.flatMap g).length ≤ (l.flatMap f).length := by
      simp only [List.length_flatMap]; exact List.sum_le_sum fun a _ => le a
    simp only [List.flatMap_cons, List.length_append] at all ⊢
    have here := le a
    obtain ⟨same, each⟩ := zip_flatMap le l (by omega)
    have first : (f a).length = (g a).length := by omega
    exact ⟨by rw [same, List.zip_append first], List.forall_mem_cons.mpr ⟨first, each⟩⟩

private theorem forall₂_zip {A B C D : Type} {R : C → D → Prop} {f : A → B} {g : A → C} :
    ∀ {l : List A} {us : List D}, List.Forall₂ R (l.map g) us →
      List.Forall₂ (fun a p => f a = p.1 ∧ R (g a) p.2) l ((l.map f).zip us)
  | [], _, _ => .nil
  | _ :: _, _, .cons read rest => .cons ⟨rfl, read⟩ (forall₂_zip rest)

section Events

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag} {sackRuns : Nat → Nat} {es : List TcpSettleEv} {done xs : List LayerEvSettle}

local notation "settleForm" =>
  formWithSettle fun l => formWithResolution Msg cfgOf secret tolPpm cfg sackRuns cookies (SettledBefore l)

/-- The call that an event of the log takes, with the answer it gives. -/
def callOf (e : CallsEv Msg) : List (Above × Up) := e.above.zip (e.up.filter isAnswer)

private theorem asked_project : (es.flatMap (settleForm).above).filterMap asked = (project es).flatMap CallsEv.above := by
  rw [project, List.flatMap_assoc, List.filterMap_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  cases e with
  | base e =>
    change ((CallsEv.above e).map TcpSettleAbove.base).filterMap asked = _
    simp [TcpSettleEv.toBase, List.filterMap_map, Function.comp_def, asked]
  | _ => rfl

/-- What the log took from above is a call that crossed, or the user of TCP refused a notice, which reads as an ABORT. -/
theorem crossed_of_above (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs) {w : Above}
    (inside : w ∈ (project es).flatMap CallsEv.above) :
    (∃ q, .above (.call (.inl q)) ∈ xs ∧ w = tcpReading.above [] (.call q)) ∨ w = .call 0 .abort := by
  rw [← asked_project (cfgOf := cfgOf) (secret := secret) (tolPpm := tolPpm) (cfg := cfg) (cookies := cookies)
    (sackRuns := sackRuns), above] at inside
  obtain ⟨s, inside, is⟩ := List.mem_filterMap.mp inside
  obtain ⟨_, w', crossed, rfl⟩ | none_ := TcpLayerTopRouteFree.mem_tookAbove _ _ _ inside
  · cases w' with
    | unit rq _ => cases rq
    | request rq => cases rq
    | refusal why => exact .inr (Option.some.inj is).symm
    | call q =>
      rcases q with q | _ | _
      · exact .inl ⟨q, crossed, (Option.some.inj is).symm⟩
      all_goals cases is
  · cases none_

private theorem replied_project :
    (es.flatMap (settleForm).up).filterMap replied = (project es).flatMap fun e => e.up.filter isAnswer := by
  rw [project, List.flatMap_assoc, List.filterMap_flatMap]
  refine List.flatMap_congr fun e _ => ?_
  cases e with
  | base e =>
    change ((CallsEv.up e).map TcpSettleUp.base).filterMap replied = _
    rw [List.filterMap_map, TcpSettleEv.toBase, List.flatMap_singleton, ← List.filterMap_eq_filter]
    rfl
  | pullReport empty => cases empty <;> rfl
  | _ => rfl

/-- No event gives more answers than it takes calls. -/
private theorem answers_le (e : CallsEv Msg) : (e.up.filter isAnswer).length ≤ e.above.length := by
  cases e with
  | host e =>
    cases e with
    | conn _ x =>
      obtain ⟨_, _, ev⟩ := x
      cases ev with
      | entry y =>
        cases y with
        | user _ c => cases c <;> exact Nat.le_refl 1
        | refused => exact Nat.le_refl 1
        | _ => exact Nat.zero_le _
      | _ => exact Nat.zero_le _
    | refused _ _ _ _ => exact Nat.le_refl _
    | _ => exact Nat.zero_le _
  | hostRefused _ ask _ => cases ask <;> exact Nat.le_refl _
  | pullReport _ _ _ => exact Nat.zero_le _
  | abortOwe _ _ _ _ _ | release _ _ _ | localSetting _ _ => exact Nat.le_refl _
  | _ => exact Nat.zero_le _

/-- **The calls that crossed**, each with its answer, are those of the log in their order, and each one that the log took has
an answer there. -/
theorem calls_in_order (answered : CallsAnswered xs)
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up)) :
    List.Forall₂ (fun c p => tcpReading.above [] (.call c.1) = p.1 ∧ tcpReading.up (.answer c.2) p.2)
      (callsIn xs) ((project es).flatMap callOf) ∧
      ∀ e ∈ project es, e.above.length = (e.up.filter isAnswer).length := by
  obtain ⟨asks, some_⟩ := crossed_calls (done := done) answered
  have told := replies_read up
  rw [← above, asked_project] at asks
  rw [replied_project] at told
  have many := some_.length_le
  have same := congrArg List.length asks
  have both := told.length_eq
  rw [List.length_map] at many same
  obtain ⟨zip, each⟩ := zip_flatMap answers_le (project es) (by omega)
  have fewer : ((project es).flatMap fun e => e.up.filter isAnswer).length ≤ ((project es).flatMap CallsEv.above).length := by
    simp only [List.length_flatMap]; exact List.sum_le_sum fun e _ => answers_le e
  rw [← some_.eq_of_length (by rw [List.length_map]; omega)] at told
  exact ⟨by unfold callOf; rw [zip, asks]; exact (forall₂_zip told).imp fun _ _ => id, each⟩

/-- The answer that an event gives to a call is the one behind the call. -/
theorem answer_of_call (answered : CallsAnswered xs)
    (above : es.flatMap (settleForm).above = tookAbove tcpReadingWithSettle done xs)
    (up : List.Forall₂ tcpReadingWithSettle.up (ups xs) (es.flatMap (settleForm).up)) {e : CallsEv Msg}
    (inside : .base e ∈ es) {ask : Above} {told : Up} (asks : e.above = [ask]) (tells : e.up = [told]) :
    ∃ a q x b, xs = a ++ .above (.call (.inl q)) :: .up (.answer (.inl x)) :: b ∧
      tcpReading.above [] (.call q) = ask ∧ tcpReading.up (.answer x) told := by
  obtain ⟨calls, each⟩ := calls_in_order answered above up
  have member : e ∈ project es := List.mem_flatMap.mpr ⟨_, inside, List.mem_singleton_self e⟩
  have one := each e member
  rw [asks, tells] at one
  have here : (ask, told) ∈ (project es).flatMap callOf := by
    refine List.mem_flatMap.mpr ⟨e, member, ?_⟩
    rw [callOf, asks, tells]
    cases is : isAnswer told <;> simp [is] at one ⊢
  obtain ⟨before, after, split⟩ := List.append_of_mem here
  obtain ⟨⟨q, x⟩, _, ⟨reads, tells⟩, -, dropped⟩ :=
    List.forall₂_cons_right_iff.mp (List.forall₂_drop_append _ _ _ (split ▸ calls))
  obtain ⟨a, b, split⟩ := callsIn_split (List.mem_of_mem_drop (dropped ▸ List.mem_cons_self))
  exact ⟨a, q, x, b, split, reads, tells⟩

end Events

end TcpTop
