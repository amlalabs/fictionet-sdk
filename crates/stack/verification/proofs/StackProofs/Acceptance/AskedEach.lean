import StackProofs.Acceptance.NotAsked

/-! # What Link's record says of the ARP requests that went

While no frame comes, the program teaches no pair and the device refuses no frame, each ARP request that went out is one row of the lists Link's rules keep of
its requests, in order, and none goes away (`Asks`). A failure on record ends later than three seconds after the clock's
start: three requests went before it, a second apart, and it is remembered for three seconds. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The address that a frame of Link asks for, when it is an ARP packet for Ethernet and IPv4. -/
def asksOf : _root_.Link.Calls.Down → Option _root_.Link.Bytes
  | .frame wire => if OfArp wire then some ((wire.drop 38).take 4) else none
  | _ => none

/-- The lengths in an ARP packet are those of Ethernet and IPv4. -/
def ForIpv4 (wire : _root_.Link.Bytes) : Prop := (wire.drop 18).take 2 = [6, 4]

theorem asked_target {src : _root_.Link.Bytes} {p : _root_.Link.Arp.Packet} {toHw : Option _root_.Link.Bytes}
    {r : _root_.Link.Eth.Request} {wire : _root_.Link.Bytes} (frame : _root_.Link.Arp.EthFrameFor src p toHw r)
    (encodes : _root_.Link.Eth.Encodes r wire) (well : _root_.Link.Arp.WellFormed p) (four : ForIpv4 wire) :
    (wire.drop 38).take 4 = p.tpa := by
  obtain ⟨-, body, -, tag⟩ := frame
  obtain ⟨-, -, -, -, -, -, pad, -, rfl⟩ := encodes
  obtain ⟨tha, tpa, sha_, spa_, -⟩ := well
  obtain ⟨hrd, pro, op, sha, spa, tha_, tpa_⟩ := p
  have head : (_root_.Link.Eth.header r).length = 14 := by simp [_root_.Link.Eth.header, tag, _root_.Link.u16, _root_.Wire.beBytes]
  simp only [ForIpv4, body, _root_.Link.Eth.Client.data, List.append_assoc] at four ⊢
  rw [show 18 = (_root_.Link.Eth.header r).length + 4 by omega, ← List.drop_drop, List.drop_left] at four
  rw [show 38 = (_root_.Link.Eth.header r).length + 24 by omega, ← List.drop_drop, List.drop_left]
  simp only [_root_.Link.Arp.bytes, _root_.Link.u16, _root_.Wire.beBytes] at four ⊢
  simp at four
  simp at tha tpa sha_ spa_ ⊢
  obtain ⟨six, four⟩ := four
  have six : sha.length = 6 := by
    have := congrArg UInt8.toNat six
    simpa [Nat.mod_eq_of_lt sha_] using this
  have four : spa.length = 4 := by
    have := congrArg UInt8.toNat four
    simpa [Nat.mod_eq_of_lt spa_] using this
  simp [List.drop_append, six, four, tha, tpa]

/-- A frame of another type is no ARP packet. -/
theorem other_type {r : _root_.Link.Eth.Request} {wire pad : _root_.Link.Bytes} {type : Nat} {d : _root_.Link.Bytes}
    (body : r.body = .typed type d) (tag : r.tag = none) (is : wire = _root_.Link.Eth.header r ++ r.body.data ++ pad)
    (type_ : type = 0x0800 ∨ type = 0x86DD) : ¬ OfArp wire := by
  subst is
  have twelve : (r.dst.toList ++ r.src.toList).length = 12 := by simp
  unfold OfArp _root_.Link.Eth.header
  rw [tag, body]
  simp only [List.append_assoc, List.nil_append]
  rw [← List.append_assoc, List.drop_left' twelve]
  simp only [_root_.Link.Eth.Client.lengthType]
  rcases type_ with rfl | rfl
  · rw [List.take_left' (show (_root_.Link.u16 0x0800).length = 2 from rfl)]; decide
  · rw [List.take_left' (show (_root_.Link.u16 0x86DD).length = 2 from rfl)]; decide

theorem six_no_arp {n : Nat} {dst : _root_.Link.Nd.Ip6} {r : _root_.Link.Eth.Request} {wire : _root_.Link.Bytes}
    (ok : _root_.Link.Nd.EthFrameOk dst r) (encodes : _root_.Link.Eth.EncodesUpTo n r wire) : ¬ OfArp wire := by
  obtain ⟨⟨d, body⟩, tag, -⟩ := ok
  obtain ⟨-, -, -, -, -, pad, -, is⟩ := encodes
  exact other_type body tag is (.inr rfl)

/-- What one event of Link does to its lists of requests and of failures. -/
theorem step_asks {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (step : _root_.Link.Calls.Step c q e q') (ether : c.bareIp = false) (long : c.unreachableMs = 3000) (owed : q.arp.owed = [])
    (came : ∀ b f t chk p, e ≠ .station (.arp b f t chk p)) (own : ∀ why dropped, e ≠ .deviceRefusedOwn why dropped)
    (four : ∀ wire, .frame wire ∈ (_root_.Link.Calls.rfc c).down e → OfArp wire → ForIpv4 wire) :
    ∃ new : List (_root_.Link.Bytes × Nat), new.map Prod.fst = ((_root_.Link.Calls.rfc c).down e).filterMap asksOf ∧
      q'.arp.asked = q.arp.asked ++ new ∧ q'.arp.unanswered = q.arp.unanswered ++ new ∧ q'.arp.owed = [] ∧
      ∀ row ∈ q'.failed4, row ∈ q.failed4 ∨ 3000 < row.2 := by
  cases e
  case station e =>
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨arp, m, made, -, rfl, -, sole⟩ := step
    cases e
    case arp => exact (came _ _ _ _ _ rfl).elim
    case request t target p r w =>
      obtain ⟨-, -, -, went, -, rfl⟩ := made
      refine ⟨[(target, t)], ?_, rfl, rfl, owed, fun _ mem => .inl mem⟩
      have mem : _root_.Link.Calls.Down.frame w ∈ (_root_.Link.Calls.rfc c).down (.station (.request t target p r w)) :=
        List.mem_singleton.mpr rfl
      show [target] = [_root_.Link.Calls.Down.frame w].filterMap asksOf
      obtain ⟨arp_, is⟩ : OfArp w ∧ (ForIpv4 w → (w.drop 38).take 4 = target) := by
        rcases went with ⟨-, ⟨-, request, well⟩, frame, encodes⟩ | ⟨-, request, well, ⟨_, -, -, -, frame⟩, encodes⟩
        all_goals
          obtain ⟨_, -, -, -, -, -, -, -, -, same⟩ := request
          exact ⟨ofArp_encodes frame encodes, fun four => (asked_target frame encodes well four).trans same⟩
      simp [asksOf, arp_, is (four w mem arp_)]
    case reply => obtain ⟨_, _, no, -⟩ := made; exact absurd (owed.symm.trans no) (by simp)
    case send f w =>
      obtain ⟨sends, rfl⟩ := made
      refine ⟨[], ?_, by simp, by simp, owed, fun _ mem => .inl mem⟩
      obtain ⟨-, dst, src, -, -, -, ⟨-, -, -, -, -, pad, -, is⟩, -⟩ := sends
      have no : ¬ OfArp w := other_type (type := _root_.Link.Eth.etherTypeIPv4) rfl rfl is (.inl rfl)
      show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf
      simp [asksOf, no]
    all_goals
      refine ⟨[], rfl, ?_⟩
      simp only [_root_.Link.Station.Step] at made
      grind
  case deviceRefusedOwn why dropped => exact absurd rfl (own why dropped)
  case arpResolutionFailed a =>
    refine ⟨[], rfl, ?_⟩
    obtain ⟨-, -, -, -, -, ⟨tries, last, -, late⟩, -, -, rfl⟩ := step
    refine ⟨by simp, by simp, owed, fun row mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .inr (by simp only [long]; omega)
    · exact .inl (List.mem_of_mem_filter mem)
  case evict claim _ =>
    refine ⟨[], rfl, ?_⟩
    simp only [_root_.Link.Calls.Step] at step
    obtain ⟨-, -, -, -, m, -, gone⟩ := step
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes, _root_.Link.Calls.State.at] at gone <;> grind
  case bareIpOut => obtain ⟨bare, -⟩ := step; exact absurd (bare.symm.trans ether) (by decide)
  case na w =>
    have no : ¬ OfArp w := by
      obtain ⟨-, -, -, _, _, _, -, -, -, ⟨-, -, ok, encodes, -⟩, -⟩ := step
      exact six_no_arp ok encodes
    refine ⟨[], by show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf; simp [asksOf, no], ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind
  case ns w =>
    have no : ¬ OfArp w := by
      obtain ⟨-, -, -, -, -, -, ⟨-, -, ok, encodes, -⟩, -⟩ := step
      exact six_no_arp ok encodes
    refine ⟨[], by show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf; simp [asksOf, no], ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind
  case dadNs w =>
    have no : ¬ OfArp w := by
      obtain ⟨-, -, -, _, -, -, -, -, -, -, ⟨-, -, ok, encodes, -⟩, -⟩ := step
      exact six_no_arp ok encodes
    refine ⟨[], by show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf; simp [asksOf, no], ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind
  case rs w =>
    have no : ¬ OfArp w := by
      obtain ⟨-, -, -, -, -, ⟨-, -, ok, encodes, -⟩, -⟩ := step
      exact six_no_arp ok encodes
    refine ⟨[], by show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf; simp [asksOf, no], ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind
  case send6 w =>
    have no : ¬ OfArp w := by
      obtain ⟨-, -, -, -, -, -, -, ⟨-, -, -, ok, encodes⟩, -⟩ := step
      exact six_no_arp ok encodes
    refine ⟨[], by show [] = [_root_.Link.Calls.Down.frame w].filterMap asksOf; simp [asksOf, no], ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step; grind
  all_goals
    refine ⟨[], rfl, ?_⟩
    simp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at step
    grind

/-- The requests `made` are the ones on Link's lists. -/
structure Asks (x : LinkHost) (made : List _root_.Link.Bytes) : Prop where
  owed : x.state.arp.owed = []
  asked : ∀ row ∈ x.state.arp.asked, row.1 ∈ made
  unanswered : x.state.arp.unanswered.map Prod.fst = made
  failed : ∀ row ∈ x.state.failed4, 3000 < row.2

/-- No frame came, no pair was taught and no frame was refused, and each ARP request that went is for one station's address: so each is on the lists. -/
theorem asks_each {c : _root_.Link.Calls.Config} {log : List LinkEvent} {x : LinkHost}
    (runs : Machines.Rfc.Runs (· = LinkHost.first c) (LinkStep c) log x) (ether : c.bareIp = false) (long : c.unreachableMs = 3000)
    (came : ∀ b f t chk p, .rule (.station (.arp b f t chk p)) ∉ log) (own : ∀ why dropped, .rule (.deviceRefusedOwn why dropped) ∉ log)
    (untaught : ∀ address mac, .neighbour address mac ∉ log)
    (four : ∀ wire, .frame wire ∈ (linkForm c).madeDown log → OfArp wire → ForIpv4 wire)
    (single : ∀ all, .broadcasts all ∈ log → ∀ a ∈ ((linkForm c).madeDown log).filterMap asksOf,
      a ∉ all ∧ a ≠ [255, 255, 255, 255] ∧ a ≠ [169, 254, 255, 255]) :
    Asks x (((linkForm c).madeDown log).filterMap asksOf) := by
  induction runs with
  | nil first => cases first; exact ⟨rfl, fun _ no => (nomatch no), rfl, fun _ no => (nomatch no)⟩
  | @snoc log q q' e _ step ih =>
    have down : (linkForm c).madeDown (log ++ [e]) = (linkForm c).madeDown log ++ (linkForm c).down e := by
      unfold Machines.Rfc.madeDown; rw [List.flatMap_append]; simp
    rw [down] at four single ⊢
    have ih := ih (fun _ _ _ _ _ mem => came _ _ _ _ _ (List.mem_append_left _ mem)) (fun _ _ mem => own _ _ (List.mem_append_left _ mem))
      (fun _ _ mem => untaught _ _ (List.mem_append_left _ mem)) (fun wire mem => four wire (List.mem_append_left _ mem)) (fun all mem a made => single all (List.mem_append_left _ mem) a
        (by rw [List.filterMap_append]; exact List.mem_append_left _ made))
    have here : e ∈ log ++ [e] := List.mem_append_right _ (List.mem_singleton.mpr rfl)
    have ruled {rule : _root_.Link.Calls.Ev} {state : _root_.Link.Calls.State}
        (step : _root_.Link.Calls.Step (q.settings c) q.state rule state)
        (came : ∀ b f t chk p, rule ≠ .station (.arp b f t chk p)) (own : ∀ why dropped, rule ≠ .deviceRefusedOwn why dropped)
        (same : (linkForm c).down e = (_root_.Link.Calls.rfc c).down rule) :
        Asks { q with state } (((linkForm c).madeDown log ++ (linkForm c).down e).filterMap asksOf) := by
      obtain ⟨new, is, asked, unanswered, owed, failed⟩ := step_asks step ether long ih.owed came own
        fun wire mem => four wire (List.mem_append_right _ (same ▸ mem))
      have is : new.map Prod.fst = ((linkForm c).down e).filterMap asksOf := by rw [same]; exact is
      rw [List.filterMap_append, ← is]
      refine ⟨owed, fun row mem => ?_, ?_, fun row mem => (failed row mem).elim (ih.failed row) id⟩
      · rcases List.mem_append.mp (asked ▸ mem) with mem | mem
        · exact List.mem_append_left _ (ih.asked row mem)
        · exact List.mem_append_right _ (List.mem_map_of_mem mem)
      · show List.map Prod.fst state.arp.unanswered = _
        rw [unanswered, List.map_append, ih.unanswered]
    cases e with
    | rule e =>
      obtain ⟨-, state, step, rfl⟩ := step
      exact ruled step (fun b f t chk p is => came b f t chk p (is ▸ here)) (fun why dropped is => own why dropped (is ▸ here)) rfl
    | address4 => obtain ⟨_, step, rfl⟩ := step; exact ruled step (by simp) (by simp) rfl
    | address6 => obtain ⟨_, step, rfl⟩ := step; exact ruled step (by simp) (by simp) rfl
    | broadcasts all =>
      cases step
      rw [show (linkForm c).down (.broadcasts all) = [] from rfl, List.append_nil] at single ⊢
      refine ⟨ih.owed, ih.asked, ?_, fun row mem => ih.failed row (List.mem_of_mem_filter mem)⟩
      rw [← ih.unanswered]
      refine congrArg _ (List.filter_eq_self.mpr fun row mem => ?_)
      classical
      refine decide_eq_true fun group => ?_
      obtain ⟨no, limited, linkLocal⟩ := single all here row.1 (ih.unanswered ▸ List.mem_map_of_mem mem)
      rcases group with is | is | ⟨_, _, _, _, -, -, mem⟩
      · exact limited is
      · exact linkLocal is
      · exact no mem
    | station new =>
      cases step
      rw [show (linkForm c).down (.station new) = [] from rfl, List.append_nil]
      exact ⟨congrArg (List.map _) ih.owed, ih.asked, ih.unanswered, ih.failed⟩
    | neighbour => exact absurd here (untaught _ _)
    | dropped address =>
      obtain ⟨-, rfl⟩ := step
      rw [show (linkForm c).down (.dropped address) = [] from rfl, List.append_nil]
      exact ⟨congrArg (List.filter _) ih.owed, ih.asked, ih.unanswered, ih.failed⟩

/-- Link asked four times for each of the addresses `all`, in the first three seconds, and for no other. Then none of them is
in a lookup of three requests at most, and another address has nothing to wait for, whatever the number of places. -/
theorem Asks.no_excuse {x : LinkHost} {made all : List _root_.Link.Bytes} (asks : Asks x made) (now : Nat) (early : now ≤ 3000)
    {places : Nat} (some_ : 0 < places) (none_else : ∀ a ∈ made, a ∈ all) (often : ∀ a ∈ all, 3 < made.count a) {hop : _root_.Link.Bytes} (other : hop ∉ all) :
    ¬ 0 < tries x.state hop ∧
    ¬ (hop ∈ (x.state.arp.asked.filter fun row => now < row.2 + 1000).map Prod.fst ∨
      places ≤ (((x.state.arp.asked.filter fun row => now < row.2 + 1000).map Prod.fst).filter fun a =>
        a ≠ hop ∧ tries x.state a ≤ 3 ∧ ¬ x.state.failed4.any fun row => row.1 = a ∧ now < row.2).eraseDups.length) := by
  refine ⟨fun waits => ?_, ?_⟩
  · obtain ⟨row, mem⟩ := List.exists_mem_of_length_pos waits
    obtain ⟨mem, is⟩ := List.mem_filter.mp mem
    exact other ((of_decide_eq_true is).1 ▸ none_else _ (asks.unanswered ▸ List.mem_map_of_mem mem))
  have listed : ∀ a ∈ (x.state.arp.asked.filter fun row => now < row.2 + 1000).map Prod.fst, a ∈ all := by
    intro a mem
    obtain ⟨row, held, rfl⟩ := List.mem_map.mp mem
    exact none_else _ (asks.asked row (List.mem_of_mem_filter held))
  rintro (mem | many)
  · exact other (listed hop mem)
  rw [List.filter_eq_nil_iff.mpr ?_] at many
  · exact absurd many (Nat.not_le.mpr some_)
  intro a mem keeps
  obtain ⟨-, few, fresh⟩ := of_decide_eq_true keeps
  have none_ : x.state.failed4.find? (·.1 == a) = none := by
    refine List.find?_eq_none.mpr fun row mem is => fresh (List.any_eq_true.mpr ⟨row, mem, decide_eq_true ⟨beq_iff_eq.mp is, ?_⟩⟩)
    exact Nat.lt_of_le_of_lt early (asks.failed row mem)
  have count : tries x.state a = made.count a := by
    unfold tries requests4
    rw [none_, ← asks.unanswered]
    simp only [List.count, List.countP_eq_length_filter, List.filter_map, List.length_map]
    simp [Function.comp_def, beq_eq_decide]
  exact absurd (count ▸ few) (Nat.not_le.mpr (often a (listed a mem)))

end StackAccept
