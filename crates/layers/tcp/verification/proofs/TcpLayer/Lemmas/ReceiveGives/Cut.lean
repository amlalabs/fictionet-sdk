import RfcFormTcpEndedReadings

/-! # A reading of a longer log, where the shorter log ended

`cut`: `xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. The last log of `xs`, when it has a
protocol event of its own, is at the same place in `ys`: there the log has the same protocol events, up to
`ProtoRel`, and gave the same octets by the end of `tl₁`; what follows it comes from `tl₂`. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerReceiveGives

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl₁ tl₂ : List (Tagged M)} {xs ys : List (Inc M)}
  {s₁ s₂ : Inc M → Nat → List (Option Bool)} {h₁ h₂ : Inc M → Bool}

/-- The logs before a place have no more protocol events than those before a later one. -/
theorem front_le (zs : List (Inc M)) {j k : Nat} (le : j ≤ k) :
    ((zs.take j).map pevs).flatten.length ≤ ((zs.take k).map pevs).flatten.length := by
  obtain ⟨more, is⟩ := List.take_prefix_take_left (l := zs) le
  rw [← is, List.map_append, List.flatten_append, List.length_append]
  omega

/-- One log more. -/
theorem front_succ {zs : List (Inc M)} {k : Nat} {z : Inc M} (at_ : zs[k]? = some z) :
    ((zs.take (k + 1)).map pevs).flatten.length = ((zs.take k).map pevs).flatten.length + (pevs z).length := by
  rw [List.take_add_one, at_]; simp

/-- `recReads_proto_align_at` for a log with a protocol event, ended or not. -/
theorem align_longer (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) {k : Nat} {x : Inc M}
    (atX : xs[k]? = some x) (some_ : x.proto ≠ []) :
    ∃ y p ext, ys[k]? = some y ∧ StartRel x.start y.start ∧ ProtoRel x.proto p ∧ y.proto = p ++ ext ∧
      pevs y = pevs x ++ ext ∧ (ended x.proto = true → ext = []) ∧
      (xs.getLast? = some x → ∀ e ∈ ext, e ∈ proj (entries (tl₂.map Tagged.ev))) := by
  rcases recReads_proto_align_at one two cleanReopen cleanListen k x atX with none_ | ⟨y, rest, at_, start, closed, live⟩
  · exact (some_ none_).elim
  have atY : ys[k]? = some y := by
    have := congrArg (·[0]?) at_
    simpa [List.getElem?_drop] using this
  cases over : ended x.proto with
  | true =>
    obtain ⟨rel, same⟩ := closed over
    exact ⟨y, y.proto, [], atY, start, rel, (List.append_nil _).symm, by rw [same, List.append_nil], fun _ => rfl,
      fun _ _ none_ => nomatch none_⟩
  | false =>
    obtain ⟨p, ext, rel, eq, own, last⟩ := live over
    exact ⟨y, p, ext, atY, start, rel, eq, own, fun is => (nomatch is), fun isLast => (last isLast).1⟩

/-- The protocol events of the logs before the last of `xs` are those of the logs before it in `ys`. -/
theorem front_events (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) :
    ∀ k, k < xs.length → ((xs.take k).map pevs).flatten = ((ys.take k).map pevs).flatten
  | 0, _ => by simp
  | k + 1, inside => by
    have atX : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have closed := ended_of_lt_pred one.2.1 atX inside
    obtain ⟨y, _, ext, atY, -, -, -, same, none_, -⟩ :=
      align_longer one two cleanReopen cleanListen atX (proto_ne_nil_of_ended closed)
    rw [none_ closed, List.append_nil] at same
    rw [List.take_add_one, List.take_add_one, atX, atY, List.map_append, List.map_append, List.flatten_append,
      List.flatten_append, front_events one two cleanReopen cleanListen k (by omega)]
    simp [same]

/-- A log of `ys` at a place of `xs` that starts in LISTEN carries no protocol event. -/
theorem listen_clean (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) {k : Nat} (inside : k < xs.length)
    {y : Inc M} (atY : ys[k]? = some y) (start : y.start = .listen) : proj (entries y.carried) = [] := by
  cases k with
  | zero => rw [(first_of_recReads two atY).2]; rfl
  | succ k =>
    have atX : xs[k]? = some xs[k] := List.getElem?_eq_getElem (by omega)
    have closed := ended_of_lt_pred one.2.1 atX inside
    obtain ⟨v, p, ext, atV, startV, rel, eq, -, none_, -⟩ :=
      align_longer one two cleanReopen cleanListen atX (proto_ne_nil_of_ended closed)
    rw [none_ closed, List.append_nil] at eq
    rw [← eq] at rel
    have next : nextStart v.toConn = nextStart xs[k].toConn :=
      (nextStart_protoRel (b₁? := none) (b₂? := none) startV.reopened_iff rel closed rfl).symm
    exact carried_clean two.2.1 atV atY (fun h =>
      listenClean_protoRel rel (cleanListen _ (List.getElem_mem _) (next.symm.trans h))) start

theorem cut (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂)
    (cleanReopen : AllReopenClean xs) (cleanListen : AllListenStartClean xs) {c : Inc M}
    (last : xs.getLast? = some c) (some_ : pevs c ≠ []) :
    ∃ y p ext mine later, ys[xs.length - 1]? = some y ∧ StartRel c.start y.start ∧
      ProtoRel c.proto p ∧ y.proto = p ++ ext ∧ pevs y = pevs c ++ ext ∧ (ended c.proto = true → ext = []) ∧
      (∀ e ∈ ext, e ∈ proj (entries (tl₂.map Tagged.ev))) ∧
      later = ((ys.drop xs.length).map fun z => z.own).flatten ∧
      y.own ++ later = mine ++ tl₂.map Tagged.ev ∧ proj (entries mine) = pevs c ∧
      receivedStream (entries mine) = receivedStream (entries c.log) ∧
      (y.start = .listen → proj (entries y.carried) = []) := by
  have atC : xs[xs.length - 1]? = some c := by rwa [← List.getLast?_eq_getElem?]
  have inside := (List.getElem?_eq_some_iff.mp atC).1
  have protoC : c.proto ≠ [] := fun none_ => some_ (by
    rw [proto_eq_carried_append_pevs] at none_; exact (List.append_eq_nil_iff.mp none_).2)
  obtain ⟨y, p, ext, atY, start, rel, eq, own, closed, from_⟩ :=
    align_longer one two cleanReopen cleanListen atC protoC
  have cleanC := fun h => carried_proj_nil one cleanListen atC (.inr h)
  have cleanY := listen_clean one two cleanReopen cleanListen (by omega) atY
  have front := front_events one two cleanReopen cleanListen (xs.length - 1) (by omega)
  rw [← proj_entries_flatten, ← proj_entries_flatten] at front
  have ownX : tl₁.map Tagged.ev = ((xs.take (xs.length - 1)).map fun z => z.own).flatten ++ c.own := by
    rw [one.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop (xs.length - 1) xs, List.drop_eq_getElem_cons inside,
      List.drop_eq_nil_of_le (by omega)]
    rw [(List.getElem?_eq_some_iff.mp atC).2]
    simp
  have ownY : (tl₁ ++ tl₂).map Tagged.ev = ((ys.take (xs.length - 1)).map fun z => z.own).flatten ++
      (y.own ++ ((ys.drop xs.length).map fun z => z.own).flatten) := by
    obtain ⟨insideY, is⟩ := List.getElem?_eq_some_iff.mp atY
    rw [two.2.2.2.2.2.1]
    conv_lhs => rw [← List.take_append_drop (xs.length - 1) ys, List.drop_eq_getElem_cons insideY, is,
      show xs.length - 1 + 1 = xs.length by omega]
    simp
  rw [List.map_append, ownX] at ownY
  generalize ((xs.take (xs.length - 1)).map fun z => z.own).flatten = before₁ at front ownY
  generalize ((ys.take (xs.length - 1)).map fun z => z.own).flatten = before₂ at front ownY
  -- The logs before are over by the end of `tl₁`: its last protocol event is in `y`.
  obtain ⟨mine, short, rest⟩ : ∃ mine, before₁ ++ c.own = before₂ ++ mine ∧
      y.own ++ ((ys.drop xs.length).map fun z => z.own).flatten = mine ++ tl₂.map Tagged.ev := by
    rcases List.append_eq_append_iff.mp ownY with ⟨m, long, -⟩ | ⟨m, long, rest⟩
    · exfalso
      have := congrArg (fun z => (proj (entries z)).length) long
      simp only [entries_append, proj_append, List.length_append, front] at this
      exact some_ (List.length_eq_zero_iff.mp (by unfold pevs; omega))
    · exact ⟨m, long, rest⟩
  have events : proj (entries mine) = pevs c := by
    have := congrArg (fun z => proj (entries z)) short
    simp only [entries_append, proj_append, front] at this
    exact (List.append_cancel_left this).symm
  refine ⟨y, p, ext, mine, _, atY, start, rel, eq, own, closed, from_ last, rfl, rest, events, ?_, cleanY⟩
  rcases List.append_eq_append_iff.mp short with ⟨q, more, eq'⟩ | ⟨q, more, eq'⟩
  · have quiet : proj (entries q) = [] := by
      rw [more, entries_append, proj_append] at front
      exact List.append_cancel_left (front.symm.trans (List.append_nil _).symm)
    exact (receives_past_front one atC cleanC eq' quiet).1.symm
  · have quiet : proj (entries q) = [] := by
      rw [more, entries_append, proj_append] at front
      exact List.append_cancel_left (front.trans (List.append_nil _).symm)
    obtain ⟨r, ownQ⟩ : ∃ r, y.own = q ++ r := by
      rw [eq', List.append_assoc] at rest
      rcases List.append_eq_append_iff.mp rest with ⟨m, is, -⟩ | ⟨m, is, -⟩
      · exfalso
        have none_ : pevs y = [] := by
          rw [is, entries_append, proj_append] at quiet
          exact (List.append_eq_nil_iff.mp quiet).1
        rw [own] at none_
        exact some_ (List.append_eq_nil_iff.mp none_).1
      · exact ⟨m, is⟩
    have all := (receives_past_front two atY cleanY (List.nil_append _).symm rfl).1
    rw [(receives_past_front two atY cleanY ownQ quiet).1, ownQ, entries_append, SendStream.receivedStream_append] at all
    have none_ : receivedStream (entries q) = [] := by
      have := congrArg List.length all
      rw [List.length_append] at this
      exact List.length_eq_zero_iff.mp (by omega)
    rw [eq', entries_append, SendStream.receivedStream_append, none_, List.nil_append]
    exact (receives_past_front one atC cleanC (List.nil_append _).symm rfl).1.symm

end TcpLayerReceiveGives
