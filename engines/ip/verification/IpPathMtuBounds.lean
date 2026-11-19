import IpErrorTrace4

namespace IpSpec.Interface

open FictionetSpec.Ip

def PathMtuRowsValid (cfg : Config) (s : Machine) : Prop :=
  ∀ e ∈ s.pathMtu, PathMtuValid cfg e.ipv6 e.mtu

theorem path_on_family (e : PathMtu) (ipv6 : Bool) (src dst : List UInt8) (tos : Nat)
    (same : e.on ipv6 src dst tos = true) : e.ipv6 = ipv6 := by
  simp only [PathMtu.on, Bool.and_eq_true, beq_iff_eq] at same
  exact same.1.1.1

theorem pathEntry_valid {cfg : Config} {s : Machine} (rows : PathMtuRowsValid cfg s)
    (ipv6 : Bool) (src dst : List UInt8) (tos initial : Nat)
    (valid : PathMtuValid cfg ipv6 initial) :
    PathMtuValid cfg (s.pathEntry ipv6 src dst tos initial).ipv6
      (s.pathEntry ipv6 src dst tos initial).mtu := by
  unfold Machine.pathEntry
  cases found : s.pathMtu.find? (·.on ipv6 src dst tos) with
  | none => exact valid
  | some e => exact rows e (List.mem_of_find?_eq_some found)

theorem pathEntry_family (s : Machine) (ipv6 : Bool) (src dst : List UInt8) (tos initial : Nat) :
    (s.pathEntry ipv6 src dst tos initial).ipv6 = ipv6 := by
  unfold Machine.pathEntry
  cases found : s.pathMtu.find? (·.on ipv6 src dst tos) with
  | none => rfl
  | some e =>
    have on : e.on ipv6 src dst tos = true :=
      List.find?_some (p := fun row : PathMtu => row.on ipv6 src dst tos) found
    exact path_on_family e ipv6 src dst tos on

theorem putPath_valid {cfg : Config} {s : Machine} (rows : PathMtuRowsValid cfg s) (e : PathMtu)
    (valid : PathMtuValid cfg e.ipv6 e.mtu) :
    ∀ p ∈ s.putPath e, PathMtuValid cfg p.ipv6 p.mtu := by
  intro p member
  simp only [Machine.putPath, List.mem_append, List.mem_filter, List.mem_singleton] at member
  rcases member with prior | same
  · exact rows p prior.1
  · subst same; exact valid

theorem pathsAfterRoutes_valid {cfg : Config} {paths : List PathMtu}
    (rows : ∀ e ∈ paths, PathMtuValid cfg e.ipv6 e.mtu) (before after : List Route) :
    ∀ e ∈ pathsAfterRoutes paths before after, PathMtuValid cfg e.ipv6 e.mtu := by
  intro e member
  obtain ⟨p, prior, same⟩ := List.mem_map.mp member
  split at same <;> subst same <;> exact rows p prior

theorem receivedPmtu_valid {cfg : Config} (valid : cfg.Valid) {s : Machine}
    (rows : PathMtuRowsValid cfg s) (c : Control) :
    ∀ e ∈ receivedPmtu cfg s c, PathMtuValid cfg e.ipv6 e.mtu := by
  cases family : c.ipv6 with
  | false =>
    unfold receivedPmtu
    simp only [family, Bool.false_eq_true, ite_false, Bool.false_and]
    split
    · apply putPath_valid rows
      let sent := s.sent.find? (quoteMatches false (errorQuote c))
      let e := s.pathEntry false (source4 (errorQuote c))
        ((sent.map (fun p => destination4 p.bytes)).getD (destination4 (errorQuote c)))
        ((sent.map (fun p => byteAt p.bytes 1)).getD (byteAt (errorQuote c) 1)) cfg.mtu4
      have initial : PathMtuValid cfg false cfg.mtu4 := ⟨valid.mtu4, Nat.le_refl _⟩
      have entry : PathMtuValid cfg e.ipv6 e.mtu := pathEntry_valid rows false _ _ _ _ initial
      have eFamily : e.ipv6 = false := pathEntry_family s false _ _ _ _
      change PathMtuValid cfg e.ipv6
        (if be16 c.bytes 6 = 0 then cfg.oldMtu e.mtu (v4TotalLength (errorQuote c)) (v4Ihl (errorQuote c) * 4)
          else max 68 (min e.mtu (be16 c.bytes 6)))
      rw [eFamily] at entry ⊢
      simp only [PathMtuValid, Bool.false_eq_true, ite_false] at entry ⊢
      split
      · have old := valid.oldMtu e.mtu (v4TotalLength (errorQuote c)) (v4Ihl (errorQuote c) * 4) entry.1
        exact ⟨old.1, Nat.le_trans old.2.1 entry.2⟩
      · have := valid.mtu4
        constructor <;> omega
    · exact rows
  | true =>
    unfold receivedPmtu
    simp only [family, ite_true, Bool.true_and]
    split
    · split
      · exact rows
      · have reportBig : 1280 ≤ be32 c.bytes 4 := by
          simp_all only [decide_eq_true_eq]; omega
        apply putPath_valid rows
        let e := s.pathEntry true (source6 (errorQuote c)) (destination6 (errorQuote c)) 0 cfg.mtu6
        have initial : PathMtuValid cfg true cfg.mtu6 := ⟨valid.mtu6, Nat.le_refl _⟩
        have entry : PathMtuValid cfg e.ipv6 e.mtu := pathEntry_valid rows true _ _ _ _ initial
        have eFamily : e.ipv6 = true := pathEntry_family s true _ _ _ _
        change PathMtuValid cfg e.ipv6
          (if be32 c.bytes 4 = 0 then cfg.oldMtu e.mtu (v4TotalLength (errorQuote c)) (v4Ihl (errorQuote c) * 4)
            else max 1280 (min e.mtu (be32 c.bytes 4)))
        rw [eFamily] at entry ⊢
        simp only [PathMtuValid, ite_true, show be32 c.bytes 4 ≠ 0 by omega, ite_false] at entry ⊢
        have := valid.mtu6
        constructor <;> omega
    · exact rows

theorem reportReceived_paths_valid {cfg : Config} (valid : cfg.Valid) {s : Machine}
    (rows : PathMtuRowsValid cfg s) (c : Control) :
    PathMtuRowsValid cfg ((reportReceived cfg s c).apply s) := by
  unfold reportReceived
  dsimp only
  split
  · exact rows
  · exact receivedPmtu_valid valid rows c

theorem icmpAction_paths_valid {cfg : Config} (valid : cfg.Valid) {s : Machine}
    {c : Control} {effect : IcmpEffect} (action : IcmpAction cfg s c effect)
    (rows : PathMtuRowsValid cfg s) : PathMtuRowsValid cfg (effect.apply s) := by
  cases action with
  | error4 | error6 => exact reportReceived_paths_valid valid rows _
  | redirect4 =>
    exact pathsAfterRoutes_valid rows _ _
  | _ => exact rows

theorem errorAction_paths_valid {cfg : Config} {s : Machine} {r : Report} {effect : IcmpEffect}
    (action : ErrorAction cfg s r effect) (rows : PathMtuRowsValid cfg s) :
    PathMtuRowsValid cfg (effect.apply s) := by cases action <;> exact rows

theorem icmpDrain_paths_valid {cfg : Config} (valid : cfg.Valid) {s after : Machine}
    (step : IcmpDrain cfg s after) (rows : PathMtuRowsValid cfg s) : PathMtuRowsValid cfg after := by
  induction step with
  | done => exact rows
  | control s after c rest effect head action drain ih =>
    apply ih
    simpa only [PathMtuRowsValid, IcmpEffect.apply] using icmpAction_paths_valid valid action rows
  | error s after r rest effect head action drain ih =>
    apply ih
    simpa only [PathMtuRowsValid, IcmpEffect.apply] using errorAction_paths_valid action rows

theorem report_pathMtu (s : Machine) (allowed : Bool) (r : Report) :
    (s.report allowed r).pathMtu = s.pathMtu := by cases allowed <;> rfl

theorem dispatch4_pathMtu {cfg h payload fr rp inv} {s after : Machine}
    (step : Dispatch4 cfg h payload fr rp inv s after) : after.pathMtu = s.pathMtu := by
  cases step <;> simp only [Machine.emit, Machine.deliver, Machine.drop, report_pathMtu]

theorem dispatch6_pathMtu {cfg p limit protocol position fragmented linkGroup} {s after : Machine}
    (step : Dispatch6 cfg p limit protocol position fragmented linkGroup s after) :
    after.pathMtu = s.pathMtu := by cases step <;> rfl

theorem receive4_pathMtu {cfg : Config} {s after : Machine} {p : Bytes} {b : LinkCast}
    (step : Receive4 cfg s p b after) : after.pathMtu = s.pathMtu := by
  cases step with
  | whole =>
    rename_i middle wf clean whole flush addressed dispatch
    rw [dispatch4_pathMtu dispatch]
    rcases flush with same | ⟨_, same⟩ <;> subst same <;> rfl
  | finish => rename_i dispatch; simpa only [Machine.put_eq] using dispatch4_pathMtu dispatch
  | _ => simp only [Machine.drop, Machine.put_eq, report_pathMtu]

theorem receive6_pathMtu {cfg : Config} {s after : Machine} {p : Bytes}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (step : Receive6 cfg s p limit nh position field first lm fragmented after) :
    after.pathMtu = s.pathMtu := by
  induction step with
  | upper => rename_i dispatch; exact dispatch6_pathMtu dispatch
  | atomic | finish => rename_i ih; exact ih
  | _ => simp only [Machine.drop, Machine.put_eq, report_pathMtu]

theorem probeEntry_valid {cfg : Config} (valid : cfg.Valid) {s : Machine}
    (rows : PathMtuRowsValid cfg s) (req : Send) (mtu : Nat) :
    PathMtuValid cfg (probeEntry cfg s req mtu).ipv6 (probeEntry cfg s req mtu).mtu := by
  have initial : PathMtuValid cfg req.ipv6 (if req.ipv6 then cfg.mtu6 else cfg.mtu4) := by
    have := valid.mtu4
    have := valid.mtu6
    cases family : req.ipv6 <;>
      simp only [PathMtuValid, Bool.false_eq_true, ite_false, ite_true] <;> omega
  exact pathEntry_valid rows _ _ _ _ _ initial

theorem probeSucceeded_valid {cfg : Config} {s : Machine} (rows : PathMtuRowsValid cfg s)
    (ipv6 : Bool) (src dst : Bytes) (tos mtu : Nat) (valid : PathMtuValid cfg ipv6 mtu) :
    PathMtuRowsValid cfg (s.probeSucceeded ipv6 src dst tos mtu) := by
  intro e member
  obtain ⟨p, prior, same⟩ := List.mem_map.mp member
  split at same
  · rename_i on
    subst same
    rw [path_on_family p ipv6 src dst tos on]
    exact valid
  · subst same
    exact rows p prior

/-- Path MTU estimates are valid through every receive, error, route change,
probe and callback. Only protocol-valid updates can alter their bounds. -/
theorem transition_paths_valid {cfg : Config} (valid : cfg.Valid) {s after : Machine} {m : Message}
    (step : Transition cfg s m after) (rows : PathMtuRowsValid cfg s) :
    PathMtuRowsValid cfg after := by
  cases step with
  | packet4 middle after p b receive handled =>
    apply icmpDrain_paths_valid valid handled
    simpa only [PathMtuRowsValid, receive4_pathMtu receive] using rows
  | packet6 middle after p lm wf addressed receive handled =>
    apply icmpDrain_paths_valid valid handled
    simpa only [PathMtuRowsValid, receive6_pathMtu receive] using rows
  | tick after now later handled => exact icmpDrain_paths_valid valid handled rows
  | portUnreachable4 | portUnreachable6 =>
    rename_i handled
    apply icmpDrain_paths_valid valid handled
    simpa only [PathMtuRowsValid, report_pathMtu, Machine.forgetDelivery] using rows
  | probe4 req mtu bytes hop routes family allowed emits fresh route =>
    exact putPath_valid rows _ (probeEntry_valid valid rows req mtu)
  | probe6 req mtu bytes hop routes family allowed emits route =>
    exact putPath_valid rows _ (probeEntry_valid valid rows req mtu)
  | probeSucceeded ipv6 src dst tos mtu ok => exact probeSucceeded_valid rows _ _ _ _ _ ok.1
  | redirect => exact pathsAfterRoutes_valid rows _ _
  | adviseNegative | linkFailureCurrent => exact pathsAfterRoutes_valid rows _ _
  | _ => exact rows

theorem run_paths_valid {cfg : Config} {s after : Machine} (initial : Initial cfg s)
    (run : Run cfg s after) : PathMtuRowsValid cfg after := by
  have empty : s.pathMtu = [] := by rw [initial_eq_start initial]; rfl
  induction run with
  | refl => intro e member; rw [empty] at member; cases member
  | step message first next ih => exact transition_paths_valid initial.1 next ih

theorem Obligations.pathMtu_valid {State : Type} {e : Engine State} (o : Obligations e)
    (cfg : Config) {s : State} (reachable : e.Reachable cfg s) : PathMtuRowsValid cfg (e.view s) := by
  obtain ⟨start, initial, run⟩ := o.initial_run cfg reachable
  exact run_paths_valid initial run

theorem emtuS4_minimum {cfg : Config} (valid : cfg.Valid) {s : Machine}
    (rows : PathMtuRowsValid cfg s) (src dst : Bytes) (tos : Nat) :
    68 ≤ emtuS4 cfg s src dst tos := by
  unfold emtuS4 Machine.knownMtu
  cases found : s.pathMtu.find? (·.on false src dst tos) with
  | none =>
    simp only [Option.map_none]
    split <;> have := valid.mtu4 <;> omega
  | some e =>
    simp only [Option.map_some]
    have row := rows e (List.mem_of_find?_eq_some found)
    have family := path_on_family e false src dst tos
      (List.find?_some (p := fun row : PathMtu => row.on false src dst tos) found)
    rw [family] at row
    exact row.1

#print axioms receivedPmtu_valid
#print axioms run_paths_valid
#print axioms Obligations.pathMtu_valid
#print axioms emtuS4_minimum

end IpSpec.Interface
