import RfcFormTcpHeldReadback
import TcpLayer.Lemmas.Data.Align.AcksRxOfTx

/-! # Which connection owes an ACK is the same under every reading of the log -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerLetGo

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
  {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}

/-- Where the clean reading has no event left and no reopening, the connection of the other reading at
that place has no event at all. -/
theorem nothing_there (reads₁ : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (reads₂ : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    (clean : Uniq.AllReopenClean xs₁) (listenClean : Uniq.AllListenStartClean xs₁)
    {j : Nat} {w : Inc Message} (at₂ : xs₂[j]? = some w)
    (before : ∀ i, j = i + 1 → ∃ x, xs₁[i]? = some x ∧ ended x.proto = true ∧
      (nextStart x.toConn = .fresh ∨ nextStart x.toConn = .listen))
    (rest : ((xs₁.drop j).map Uniq.pevs).flatten = []) : w.proto = [] := by
  have ⟨carried, prefix_⟩ : proj (entries w.carried) = [] ∧
      ((xs₁.take j).map Uniq.pevs).flatten = ((xs₂.take j).map Uniq.pevs).flatten := by
    cases j with
    | zero => exact ⟨by rw [(Uniq.first_of_recReads reads₂ at₂).2]; rfl, by simp⟩
    | succ i =>
      obtain ⟨x, atX, closed, next⟩ := before i rfl
      obtain ⟨y, atY, start, rel, same⟩ :=
        Uniq.align_same reads₁ reads₂ clean listenClean atX (Uniq.proto_ne_nil_of_ended closed)
      constructor
      · obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := Uniq.follows_at none xs₂ i y w reads₂.2.1 atY at₂
        have next₂ : nextStart y.toConn b = nextStart x.toConn :=
          (Uniq.nextStart_protoRel (b₁? := b) (b₂? := b) start.reopened_iff rel closed rfl).symm
        rw [next₂] at how
        change (match w.start with
          | .fresh => w.carried = []
          | .listen => w.carried = listenCarried y.agreed y.toConn.log
          | .reopened => _ | .resumed _ => _) at carried
        have startW : w.start = .fresh ∨ w.start = .listen := by
          rcases how with h | ⟨-, h⟩
          · rw [h]; exact next
          · exact .inl h
        rcases startW with fresh | listen
        · rw [fresh] at carried; rw [carried]; rfl
        · rw [listen] at carried how
          have next : nextStart x.toConn = .listen := by
            rcases how with h | ⟨h, -⟩
            · exact h.symm
            · exact h
          rw [carried, Uniq.proj_listenCarried,
            ← Uniq.startPrefix_proj_protoRel (a₁ := x.agreed) (l₁ := x.log) rel]
          exact listenClean x (List.mem_of_getElem? atX) next
      · rw [List.take_add_one, List.take_add_one, atX, atY, List.map_append, List.map_append,
          List.flatten_append, List.flatten_append,
          Uniq.prefix_pevs_eq reads₁ reads₂ clean listenClean i (List.getElem?_eq_some_iff.mp atX).1]
        simp [same]
  have events : (xs₁.map Uniq.pevs).flatten = (xs₂.map Uniq.pevs).flatten := by
    rw [← Uniq.proj_entries_flatten, ← Uniq.proj_entries_flatten, ← reads₁.2.2.2.2.2.1,
      ← reads₂.2.2.2.2.2.1]
  rw [← List.take_append_drop j xs₁, ← List.take_append_drop j xs₂, List.map_append, List.map_append,
    List.flatten_append, List.flatten_append, rest, List.append_nil, prefix_] at events
  have none_ := List.self_eq_append_right.mp events
  obtain ⟨inside, eq⟩ := List.getElem?_eq_some_iff.mp at₂
  rw [List.drop_eq_getElem_cons inside, eq, List.map_cons, List.flatten_cons, List.append_eq_nil_iff] at none_
  rw [Uniq.proto_eq_carried_append_pevs, carried, none_.1]; rfl

/-- A connection open in one reading, with an event of the protocol, is open in the clean reading, with
the same events up to the SYN it was opened again with. The other direction is
`TcpLayerSizeRefusal.last_protoRel`. -/
theorem open_in_clean (reads₁ : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (reads₂ : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    (clean : Uniq.AllReopenClean xs₁) (listenClean : Uniq.AllListenStartClean xs₁)
    {c₂ : Inc Message} (member : c₂ ∈ xs₂) (live : ended c₂.proto = false)
    (some₂ : c₂.proto ≠ []) :
    ∃ c₁ ∈ xs₁, ended c₁.proto = false ∧ Uniq.ProtoRel c₁.proto c₂.proto := by
  have at₂ : xs₂[xs₂.length - 1]? = some c₂ := by
    obtain ⟨k, atK⟩ := List.mem_iff_getElem?.mp member
    rw [← List.getLast?_eq_getElem?]
    exact Uniq.getLast_of_live reads₂.2.1 atK live
  have inside₂ := (List.getElem?_eq_some_iff.mp at₂).1
  -- The same place in the clean reading, if it is there with an event, holds the same connection.
  by_cases there : ∃ c, xs₁[xs₂.length - 1]? = some c ∧ c.proto ≠ []
  · obtain ⟨c₁, at₁, some₁⟩ := there
    obtain ⟨c, atC, -, rel, -⟩ := Uniq.align_same reads₁ reads₂ clean listenClean at₁ some₁
    rw [at₂] at atC
    obtain rfl := Option.some.inj atC
    exact ⟨c₁, List.mem_of_getElem? at₁, (Uniq.ended_protoRel rel).trans live, rel⟩
  -- Otherwise the clean reading has nothing there, and a connection of the other reading must have an event.
  exfalso
  have some_at : ∀ {j : Nat} {w : Inc Message}, xs₂[j]? = some w → w.proto ≠ [] := by
    intro j w atW
    have insideW := (List.getElem?_eq_some_iff.mp atW).1
    by_cases last : j + 1 < xs₂.length
    · exact Uniq.proto_ne_nil_of_ended (Uniq.ended_of_lt_pred reads₂.2.1 atW last)
    · rw [show j = xs₂.length - 1 by omega, at₂] at atW
      obtain rfl := Option.some.inj atW
      exact some₂
  -- A connection of the clean reading without an event is its last, and none was opened again there.
  have silent : ∀ {j : Nat} {c : Inc Message}, xs₁[j]? = some c → c.proto = [] → j < xs₂.length → False := by
    intro j c atC none_ inside
    refine some_at (List.getElem?_eq_getElem inside)
      (nothing_there reads₁ reads₂ clean listenClean (List.getElem?_eq_getElem inside) ?_ ?_)
    · rintro i rfl
      have insideC := (List.getElem?_eq_some_iff.mp atC).1
      have atX : xs₁[i]? = some xs₁[i] := List.getElem?_eq_getElem (by omega)
      refine ⟨xs₁[i], atX, Uniq.ended_of_lt_pred reads₁.2.1 atX insideC, ?_⟩
      obtain ⟨b, ⟨-, how, carried⟩, -, -⟩ := Uniq.follows_at none xs₁ i xs₁[i] c reads₁.2.1 atX atC
      change c.start = nextStart xs₁[i].toConn ∨ (nextStart xs₁[i].toConn = .listen ∧ c.start = .fresh) at how
      rcases how with h | ⟨h, -⟩
      · rw [← h]
        change (match c.start with
          | .fresh => _ | .listen => _
          | .reopened => ∃ x y m, xs₁[i].toConn.log.getLast? = some (.entry (.received x m)) ∧
              y.d.action = .process ∧ c.carried = reopenCarried xs₁[i].toConn.log y m
          | .resumed _ => False) at carried
        cases start : c.start with
        | fresh => exact .inl rfl
        | listen => exact .inr rfl
        | reopened =>
          rw [start] at carried
          obtain ⟨-, y, m, -, -, eq⟩ := carried
          rw [Uniq.proto_eq_carried_append_pevs, eq, reopenCarried_proj] at none_
          cases none_
        | resumed r => rw [start] at carried; exact carried.elim
      · exact .inr h
    · have last := Uniq.getLast_of_live reads₁.2.1 atC (by rw [none_]; rfl)
      obtain ⟨insideC, eq⟩ := List.getElem?_eq_some_iff.mp atC
      have end_ : j + 1 = xs₁.length := by
        by_contra more
        have closed := Uniq.ended_of_lt_pred reads₁.2.1 atC (by omega)
        rw [none_] at closed; cases closed
      rw [List.drop_eq_getElem_cons insideC, eq, List.drop_eq_nil_of_le (by omega)]
      rw [Uniq.proto_eq_carried_append_pevs] at none_
      simpa using (List.append_eq_nil_iff.mp none_).2
  cases at₁ : xs₁[xs₂.length - 1]? with
  | some c =>
    by_cases none_ : c.proto = []
    · exact silent at₁ none_ inside₂
    · exact there ⟨c, at₁, none_⟩
  | none =>
    have short := List.getElem?_eq_none_iff.mp at₁
    have some₁ : 0 < xs₁.length := by
      obtain ⟨⟨c, rest, rfl, -⟩, -⟩ := reads₁; simp
    have atK : xs₁[xs₁.length - 1]? = some xs₁[xs₁.length - 1] := List.getElem?_eq_getElem (by omega)
    by_cases none_ : xs₁[xs₁.length - 1].proto = []
    · exact silent atK none_ (by omega)
    · -- The clean reading's last connection ended, and no other was opened after it.
      obtain ⟨y, atY, -, rel, -⟩ := Uniq.align_same reads₁ reads₂ clean listenClean atK none_
      have closed := (Uniq.ended_protoRel rel).trans (Uniq.ended_of_lt_pred reads₂.2.1 atY (by omega))
      have inside : xs₁.length < xs₂.length := by omega
      refine some_at (List.getElem?_eq_getElem inside)
        (nothing_there reads₁ reads₂ clean listenClean (List.getElem?_eq_getElem inside) ?_ (by simp))
      intro i same
      obtain rfl : i = xs₁.length - 1 := by omega
      exact ⟨_, atK, closed, reads₁.2.2.2.2.1 _ (by rw [List.getLast?_eq_getElem?]; exact atK) closed⟩

end TcpLayerLetGo
