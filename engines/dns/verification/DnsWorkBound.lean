import DnsMemory
import DnsWork

/-!
Work in the engine relation, measured as scheduling turns. One external
event can contain a whole `Service` and `AnswerAll` derivation; counting
only the outer Transition would miss both. Expiry and idle scans are also
charged by the number of entries they visit. Parser traversal is separate
in `Dns.Work` and includes unsuccessful decoding.

This is a logical step count. It does not assign unit cost to the evaluation
of all predicates or to zone selection, RRSet normalization, encoding, or
the implementation of a turn. Those require their own operation counts.
-/

namespace DnsEngine.Interface

/-- The cache invariant already proved for the real decoder supplies the
stored-name bound needed by the indexed cost model. -/
theorem cacheBounded_of_valid {tbl : Dns.Table} (ht : TableNamesValid tbl) :
    Dns.Work.CacheBounded tbl := by
  intro key name lookup
  obtain ⟨entry, he, hname⟩ := List.mem_map.mp (lookup_mem_snd lookup)
  have valid := ht entry he
  have bound := Nat.le_trans (Dns.Work.name_length_le_wireLength entry.2) valid.2
  exact hname ▸ bound

/-- Every RDATA name sequence, including malformed input and oversized
declared counts, pays linearly for its available wire region. Successful
names pay only for their consumed bytes; the first failure ends the loop.
Both legacy compressed and uncompressed receiver profiles are covered. -/
theorem namesWork_bound (msg : Dns.Bytes) (compressed : Bool) (limit : Nat)
    (hl : limit ≤ msg.length) : ∀ k pos tbl, TableNamesValid tbl →
      Dns.Work.namesWork msg compressed limit k pos tbl ≤ 520 * (limit - pos + 1)
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, pos, tbl, ht => by
    have hc : TableNamesValid (if compressed then tbl else []) := by
      cases compressed with
      | false => intro entry he; cases he
      | true => exact ht
    cases hn : Dns.decodeName msg (if compressed then tbl else []) limit pos with
    | error err =>
      rw [Dns.Work.namesWork, hn]
      have h := Dns.Work.nameWork_bound msg _ (cacheBounded_of_valid hc) limit pos
      change Dns.Work.nameWork msg (if compressed then tbl else []) limit pos + 0 ≤ _
      omega
    | ok result =>
      obtain ⟨name, next, entries⟩ := result
      rw [Dns.Work.namesWork, hn]
      have hp := Dns.Work.decodeName_progress hn
      have valid := decodeName_valid hl hc hn
      have ht' : TableNamesValid (if compressed then entries else entries ++ tbl) := by
        cases compressed
        · intro entry he
          rcases List.mem_append.mp he with he | he
          · exact valid.2 entry he
          · exact ht entry he
        · exact valid.2
      have work : Dns.Work.nameWork msg (if compressed then tbl else []) limit pos ≤
          520 * (next - pos) := by
        simp only [Dns.decodeName, bind, Except.bind] at hn
        split at hn
        · cases hn
        · rename_i result hr
          obtain ⟨ls, tpos, tail, e⟩ := result
          split at hn
          · cases hn
          · cases hn
            exact Dns.Work.nameWork_consumed (cacheBounded_of_valid hc) hr
      have rest := namesWork_bound msg compressed limit hl k next _ ht'
      change Dns.Work.nameWork msg (if compressed then tbl else []) limit pos +
        Dns.Work.namesWork msg compressed limit k next
          (if compressed then entries else entries ++ tbl) ≤ _
      omega

/-- Exactly the Service derivation, retaining its number of turns. -/
inductive ServiceWork (cfg : Config) : List Pending → State → State → Nat → Prop
  | nil (s : State) : ServiceWork cfg [] s s 0
  | cons {p ps s mid t n} : ServiceOne cfg p s mid → ServiceWork cfg ps mid t n →
      ServiceWork cfg (p :: ps) s t (n + 1)

theorem ServiceWork.erase {cfg : Config} {ps : List Pending} {s t : State} {n : Nat}
    (h : ServiceWork cfg ps s t n) : Service cfg ps s t := by
  induction h with
  | nil => exact .nil _
  | cons one _ ih => exact .cons _ _ _ _ _ one ih

theorem ServiceWork.turns {cfg : Config} {ps : List Pending} {s t : State} {n : Nat}
    (h : ServiceWork cfg ps s t n) : n = ps.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, ih]

theorem Service.withWork {cfg : Config} {ps : List Pending} {s t : State}
    (h : Service cfg ps s t) : ServiceWork cfg ps s t ps.length := by
  induction h with
  | nil => exact .nil _
  | cons _ _ _ _ _ one _ ih => exact .cons one ih

/-- Every answer turn must remove its selected held query. -/
inductive AnswerWork (cfg : Config) : State → State → Nat → Prop
  | done (s : State) : s.asked = [] → AnswerWork cfg s s 0
  | answer {s t : State} {a : Asked} {n : Nat} :
      a ∈ s.asked → connected s a.route = true → s.now < a.deadline →
      AnswerWork cfg (touch (answerQuestion cfg s a) a.route) t n →
      AnswerWork cfg s t (n + 1)

theorem AnswerWork.erase {cfg : Config} {s t : State} {n : Nat}
    (h : AnswerWork cfg s t n) : AnswerAll cfg s t := by
  induction h with
  | done s empty => exact .done s empty
  | answer ha hc hd _ ih => exact .answer _ _ _ ha hc hd ih

theorem AnswerWork.bound {cfg : Config} {s t : State} {n : Nat}
    (h : AnswerWork cfg s t n) : n ≤ s.asked.length := by
  induction h with
  | done => exact Nat.zero_le _
  | @answer s t a n ha hc hd _ ih =>
    rw [touch_asked] at ih
    have hf : (s.asked.filter fun x => x.handle != a.handle).length < s.asked.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨a, ha, by simp⟩
    change n ≤ (s.asked.filter fun x => x.handle != a.handle).length at ih
    omega

theorem AnswerAll.withWork {cfg : Config} {s t : State} (h : AnswerAll cfg s t) :
    ∃ n, AnswerWork cfg s t n := by
  induction h with
  | done s empty => exact ⟨0, .done s empty⟩
  | answer _ _ _ ha hc hd _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, .answer ha hc hd ih⟩

private theorem advance_lists (cfg : Config) (s : State) (elapsed : Nat) :
    (advance cfg s elapsed).lookups.length ≤ s.lookups.length ∧
    (advance cfg s elapsed).asked.length ≤ s.asked.length := by
  have hf := foldl_inv (fun t : State => t.lookups.length ≤ s.lookups.length ∧ t.asked = s.asked)
    (fun acc p => finish acc p
      (.failed (if p.request.deadline ≤ acc.now then .timeout else .exhausted)))
    (by
      intro acc p h
      exact ⟨Nat.le_trans (List.length_filter_le _ _) h.1, h.2⟩)
  obtain ⟨hl, ha⟩ := hf
    ({ s with now := s.now + elapsed }.lookups.filter fun p =>
      p.request.deadline ≤ s.now + elapsed || p.remaining == 0)
    { s with now := s.now + elapsed } ⟨Nat.le_refl _, rfl⟩
  refine ⟨hl, ?_⟩
  change (List.filter _ _).length ≤ _
  exact Nat.le_trans (List.length_filter_le _ _) (by rw [ha]; exact Nat.le_refl _)

/-- Costed version of exactly the existing step relation. Non-tick events
have one turn. A tick also visits the lookup, question and connection
lists, services every remaining lookup, and answers every remaining query. -/
inductive WorkTransition (cfg : Config) : State → Input → Option Output → State → Nat → Prop
  | event {s i o t} : (∀ e, i ≠ .tick e) → Transition cfg s i o t →
      WorkTransition cfg s i o t 1
  | tick {s mid final : State} {elapsed service answers : Nat} :
      ServiceWork cfg (advance cfg s elapsed).lookups (advance cfg s elapsed) mid service →
      AnswerWork cfg mid final answers →
      WorkTransition cfg s (.tick elapsed) none (closeIdle cfg final)
        (1 + s.lookups.length + s.asked.length + s.connections.length + service + answers)

theorem WorkTransition.erase {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    {n : Nat} (h : WorkTransition cfg s i o t n) : Transition cfg s i o t := by
  cases h with
  | event _ step => exact step
  | tick service answers => exact .tick _ _ _ _ service.erase answers.erase

/-- No transition, including any legal scheduling choice, is omitted. -/
theorem Transition.withWork {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    (h : Transition cfg s i o t) : ∃ n, WorkTransition cfg s i o t n := by
  classical
  by_cases htick : ∃ e, i = .tick e
  · obtain ⟨e, rfl⟩ := htick
    cases h with
    | tick mid final elapsed service answers =>
      obtain ⟨n, hn⟩ := AnswerAll.withWork answers
      exact ⟨_, .tick (Service.withWork service) hn⟩
  · exact ⟨1, .event (fun e he => htick ⟨e, he⟩) h⟩

/-- Independent of elapsed time and peer history. -/
def turnBudget (cfg : Config) : Nat := 1 + 3 * cfg.maxRetained + 2 * cfg.maxPending

theorem reachable_work_bound {cfg : Config} {s t : State} {i : Input} {o : Option Output}
    {n : Nat} (hs : Reachable cfg s) (h : WorkTransition cfg s i o t n) :
    n ≤ turnBudget cfg := by
  have hm := reachable_memory hs
  obtain ⟨ho, ha, hc, hop, hl⟩ := retained_lists_bound hm.retained
  cases h with
  | event => unfold turnBudget; omega
  | @tick mid final elapsed service answers sw aw =>
    have hservice := sw.turns
    have hanswers := aw.bound
    have hheld := (sameHeld_service sw.erase).1
    have hadv := advance_lists cfg s elapsed
    rw [hheld] at hanswers
    have hasked := hm.asked.1
    unfold turnBudget
    omega

/-! A separate measure for the recursive resolver's inner CNAME chase.
Each round charges the full record scans, history scan and alias append,
including ones that short-circuit early. Names are compared as semantic
values here; an implementation must charge their octets separately.
-/

/-- Upper traversal count for the actual branches of `chase`. -/
def chaseWork (rs : List Dns.RR) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Dns.Name → List Dns.Name → List Dns.RR → Nat
  | 0, _, _, _ => 1
  | fuel + 1, name, seen, aliases =>
    let node := rs.filter fun r => sameName r.name name && (cls.val == 255 || r.rclass == cls)
    let data := node.filter fun r => decide (Dns.QuestionSelectsType qt r.type.val)
    let scans := 3 + 4 * rs.length + seen.length + aliases.length
    scans +
      if !data.isEmpty then 0
      else match cnameTarget node with
      | none => 0
      | some target =>
        if (name :: seen).any (sameName target) then 0
        else chaseWork rs qt cls fuel target (name :: seen)
          (aliases ++ node.filter (fun r => r.type.val == 5))

/-- Configured rounds, input records, and already bounded retained history.
The recurrence includes growth of the history and alias append each round. -/
def chaseBudget (records : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, held => 3 + 4 * records + held + chaseBudget records fuel (held + records + 1)

theorem chaseBudget_held (records fuel : Nat) {a b : Nat} (h : a ≤ b) :
    chaseBudget records fuel a ≤ chaseBudget records fuel b := by
  induction fuel generalizing a b with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    simp only [chaseBudget]
    exact Nat.add_le_add (by omega) (ih (by omega))

theorem chaseBudget_fuel (records held : Nat) {a b : Nat} (h : a ≤ b) :
    chaseBudget records a held ≤ chaseBudget records b held := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step b h ih =>
    apply Nat.le_trans ih
    rw [chaseBudget]
    exact Nat.le_trans (chaseBudget_held records b (by omega)) (Nat.le_add_left _ _)

theorem chaseWork_bound (rs : List Dns.RR) (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (name : Dns.Name) (seen : List Dns.Name) (aliases : List Dns.RR) :
    chaseWork rs qt cls fuel name seen aliases ≤
      chaseBudget rs.length fuel (seen.length + aliases.length) := by
  induction fuel generalizing name seen aliases with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    rw [chaseWork, chaseBudget]
    have base : 3 + 4 * rs.length + seen.length + aliases.length =
        3 + 4 * rs.length + (seen.length + aliases.length) := by omega
    rw [base]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · exact Nat.zero_le _
        · rename_i target ht hloop
          apply Nat.le_trans (ih target (name :: seen) _)
          apply chaseBudget_held
          have hn := List.length_filter_le
            (fun r : Dns.RR => sameName r.name name && (cls.val == 255 || r.rclass == cls)) rs
          have hc := List.length_filter_le (fun r : Dns.RR => r.type.val == 5)
            (rs.filter fun r => sameName r.name name && (cls.val == 255 || r.rclass == cls))
          simp only [List.length_cons, List.length_append]
          omega

/-- The inner reply chase cannot depend on an unbounded earlier peer
history. Its retained arguments are supplied by the existing reachable
memory invariant, not by a caller assuming a bound on the work itself. -/
theorem reachable_chase_work {cfg : Config} {s : State} (hs : Reachable cfg s)
    {p : Pending} (hp : p ∈ s.lookups) (rs : List Dns.RR) :
    chaseWork rs p.current.qtype.val p.current.qclass p.remaining p.current.qname
        p.seen p.aliases ≤
      chaseBudget rs.length cfg.workLimit (2 * (cfg.workLimit * (receivedRecordLimit + 1))) := by
  have hm := reachable_memory hs
  have traces := hm.traces p hp
  obtain ⟨ha, hn, _⟩ := hm.aliases p hp
  apply Nat.le_trans (chaseWork_bound _ _ _ _ _ _ _)
  apply Nat.le_trans (chaseBudget_fuel _ _ (by omega : p.remaining ≤ cfg.workLimit))
  apply chaseBudget_held
  omega

/-- The authoritative planner's recursive CNAME rounds. Zone and RRSet
selection are declarative operations in the engine relation; this counts
every call of `answerIn`, including the exhausting call at zero fuel. -/
def answerInVisits (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Dns.Name → List Dns.Name → Option Bool → Nat
  | 0, _, _, _ => 1
  | fuel + 1, name, seen, first =>
    match bestZone zs name cls with
    | none => 1
    | some z =>
      match z.cutFor name with
      | some _ => 1
      | none =>
        match z.source name with
        | none => 1
        | some src =>
          let node := (atName z.eligible src cls).map fun r => { r with name := name }
          match cnameTarget node with
          | none => 1
          | some target =>
            if qt = 5 || qt = 255 then 1
            else if (name :: seen).any (sameName target) then 1
            else 1 + answerInVisits zs qt cls fuel target (name :: seen) (some (first.getD true))

theorem answerInVisits_bound (zs : List Zone) (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (name : Dns.Name) (seen : List Dns.Name) (first : Option Bool) :
    answerInVisits zs qt cls fuel name seen first ≤ fuel + 1 := by
  fun_induction answerInVisits zs qt cls fuel name seen first <;> omega

/-- QCLASS ANY executes every configured class; the class list is trusted
provisioning, not a new cap on configuration. -/
def authorityVisits (zs : List Zone) (fuel : Nat) (q : Dns.Question) : Nat :=
  if q.qclass.val = 255 then
    1 + (((zs.map (·.rclass)).eraseDups).map fun cls =>
      answerInVisits zs q.qtype.val cls fuel q.qname [] none).sum
  else 1 + answerInVisits zs q.qtype.val q.qclass fuel q.qname [] none

theorem authorityVisits_bound (zs : List Zone) (fuel : Nat) (q : Dns.Question) :
    authorityVisits zs fuel q ≤ 1 + ((zs.map (·.rclass)).eraseDups.length + 1) * (fuel + 1) := by
  have sumBound : ∀ classes : List (Fin (2^16)),
      (classes.map fun cls => answerInVisits zs q.qtype.val cls fuel q.qname [] none).sum ≤
        classes.length * (fuel + 1) := by
    intro classes
    induction classes with
    | nil => simp
    | cons cls classes ih =>
      have h := answerInVisits_bound zs q.qtype.val cls fuel q.qname [] none
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  unfold authorityVisits
  split
  · have h := sumBound (zs.map (·.rclass)).eraseDups
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · have h := answerInVisits_bound zs q.qtype.val q.qclass fuel q.qname [] none
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- A DNAME substitution and a CNAME hop each spend one primary lookup
round. A round can inspect the selected zone and the current path. -/
def primaryAnswerInVisits (zs : List Zone) (qt : Nat) (cls : Fin (2^16)) :
    Nat → Dns.Name → List Dns.Name → Nat
  | 0, _, _ => 1
  | fuel+1, n, seen =>
    match bestZone zs n cls with
    | none => 1
    | some z =>
      match z.dnameFor n cls with
      | some (_, .yxdomain) => 1
      | some (_, .redirected target) =>
        if qt = 5 || (n :: seen).any (sameName target) then 1
        else 1 + primaryAnswerInVisits zs qt cls fuel target (n :: seen)
      | _ =>
        match z.cnameHop n qt cls with
        | none => 1
        | some (target, _) =>
          if (n :: seen).any (sameName target) then 1
          else 1 + primaryAnswerInVisits zs qt cls fuel target (n :: seen)

theorem primaryAnswerInVisits_bound (zs : List Zone) (qt : Nat) (cls : Fin (2^16))
    (fuel : Nat) (name : Dns.Name) (seen : List Dns.Name) :
    primaryAnswerInVisits zs qt cls fuel name seen ≤ fuel + 1 := by
  fun_induction primaryAnswerInVisits zs qt cls fuel name seen <;> omega

def primaryAuthorityVisits (zs : List Zone) (fuel : Nat) (q : Dns.Question) : Nat :=
  if q.qclass.val = 255 then
    1 + (((zs.map (·.rclass)).eraseDups).map fun cls =>
      primaryAnswerInVisits zs q.qtype.val cls fuel q.qname []).sum
  else 1 + primaryAnswerInVisits zs q.qtype.val q.qclass fuel q.qname []

theorem primaryAuthorityVisits_bound (zs : List Zone) (fuel : Nat) (q : Dns.Question) :
    primaryAuthorityVisits zs fuel q ≤ 1 + ((zs.map (·.rclass)).eraseDups.length + 1) * (fuel + 1) := by
  have sumBound (classes : List (Fin (2^16))) :
      (classes.map fun cls => primaryAnswerInVisits zs q.qtype.val cls fuel q.qname []).sum ≤
        classes.length * (fuel + 1) := by
    induction classes with
    | nil => simp
    | cons cls classes ih =>
      have h := primaryAnswerInVisits_bound zs q.qtype.val cls fuel q.qname []
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  unfold primaryAuthorityVisits
  split
  · have h := sumBound (zs.map (·.rclass)).eraseDups
    simp only [Nat.add_mul, Nat.one_mul]
    omega
  · have h := primaryAnswerInVisits_bound zs q.qtype.val q.qclass fuel q.qname []
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Costed runs carry every original transition, its actual output and
next state, the input admission proof, and the total turn count. -/
inductive WorkRun (cfg : Config) : State → List Input → List (Option Output) → State → Nat → Prop
  | nil (s : State) : WorkRun cfg s [] [] s 0
  | cons {s mid t : State} {i : Input} {o : Option Output} {is os : _} {n rest : Nat} :
      InputBelow cfg s i → WorkTransition cfg s i o mid n → WorkRun cfg mid is os t rest →
      WorkRun cfg s (i :: is) (o :: os) t (n + rest)

theorem WorkRun.erase {cfg : Config} {s t : State} {is : List Input}
    {os : List (Option Output)} {n : Nat} (h : WorkRun cfg s is os t n) : Run cfg s is os t := by
  induction h with
  | nil => exact .nil _
  | cons _ step _ ih => exact .cons _ _ _ _ _ _ _ step.erase ih

theorem run_work_bound {cfg : Config} {s t : State} {is : List Input}
    {os : List (Option Output)} {n : Nat} (h : WorkRun cfg s is os t n) (hs : Reachable cfg s) :
    n ≤ is.length * turnBudget cfg := by
  induction h with
  | nil => simp
  | @cons s mid t i o is os n rest hi step tail ih =>
    have head := reachable_work_bound hs step
    have rest := ih (.step hs hi step.erase)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Every actual run of a conforming engine, rather than just a chosen
costed witness, has the bound. The same inputs, outputs and final view
occur in both the implementation run and the costed spec run. -/
theorem Obligations.run_work_bound {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg)
    (is : List Input) (st : σ) (hs : impl.Reachable cfg st) (hb : impl.AllBelow cfg st is) :
    ∃ n, WorkRun cfg (impl.view st) is (impl.run st is).1 (impl.view (impl.run st is).2) n ∧
      n ≤ is.length * turnBudget cfg := by
  have costed : ∀ is st, impl.Reachable cfg st → impl.AllBelow cfg st is →
      ∃ n, WorkRun cfg (impl.view st) is (impl.run st is).1 (impl.view (impl.run st is).2) n := by
    intro inputs
    induction inputs with
    | nil => intro st _ _; exact ⟨0, .nil _⟩
    | cons i inputs ih =>
      intro st hs hb
      obtain ⟨cost, step⟩ := Transition.withWork (h.refines cfg hc st i hs hb.1)
      obtain ⟨rest, tail⟩ := ih (impl.step st i).2 (.step st i hs hb.1) hb.2
      exact ⟨cost + rest, .cons hb.1 step tail⟩
  obtain ⟨n, hn⟩ := costed is st hs hb
  exact ⟨n, hn, DnsEngine.Interface.run_work_bound hn (h.reachable hc hs)⟩

/-- One complete wire message followed by any actual permitted engine
transition. This joins the message parser's turns to the nested engine
turns without treating decoding as a free outer event. -/
theorem reachable_wire_work_bound {cfg : Config} {s t : State} (hs : Reachable cfg s)
    {route : Route} {b : Dns.Bytes} {i : Input} {o : Option Output}
    (_hd : Delivers route b i) (step : Transition cfg s i o t) :
    ∃ n, WorkTransition cfg s i o t n ∧
      n + Dns.Work.messageTurns receiverProfile b ≤
        turnBudget cfg + 4 * (b.length + 1) + 1 := by
  obtain ⟨n, hn⟩ := Transition.withWork step
  have he := reachable_work_bound hs hn
  have hp := Dns.Work.messageTurns_bound receiverProfile b
  refine ⟨n, hn, ?_⟩
  omega

#print axioms ServiceWork.turns
#print axioms namesWork_bound
#print axioms AnswerWork.bound
#print axioms Transition.withWork
#print axioms reachable_work_bound
#print axioms chaseWork_bound
#print axioms reachable_chase_work
#print axioms answerInVisits_bound
#print axioms authorityVisits_bound
#print axioms run_work_bound
#print axioms Obligations.run_work_bound
#print axioms reachable_wire_work_bound

end DnsEngine.Interface
