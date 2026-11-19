import DnsEngineRust.ServiceTcp

/-! # One lookup row rewritten, and one unit of its work

* `spend_spec`: `retry::Dns::spend` takes one unit of the row's work, with
  its two credits (`pendingCredits`); nothing at none.
* `rel_set_row`: writing one live row keeps `Rel`, with the spec's lookups
  rewritten at that position, when the row keeps its request, its current
  name and its transmissions, keeps `RowOk`, and the credits follow its
  work. The reduce and server-removal steps use it.
* `rel_clear_row`: the same for a row whose transmissions are all gone
  (the retries), with its queued queries dropped from the queue: the spec
  state is `clearQueries` of the old row. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

theorem set_set_same {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x y : α) :
    (v.set i x).set i y = v.set i y := by
  apply Std.Array.ext
  simp [Array.set_val_eq, List.set_set]

/-- `retry::Dns::spend` on slot `slot`, holding row `p`: one unit of work
less (none at none), and two credits less with it. -/
theorem spend_spec (st : Dns B L S A C Q P X) (slot : Usize) (hslotL : slot.val < L.val)
    {p : Pending S A} (hpe : st.lookups.rows.val[slot.val]'(by rw [array_length]; exact hslotL) = p)
    (hcr : 2 * p.remaining.val + 1 ≤ st.client_credits.val) :
    ∃ (r' : U32) (c' : U64), retry.Dns.spend st slot = ok { st with
        client_credits := c'
        lookups := { st.lookups with rows := st.lookups.rows.set slot { p with remaining := r' } } } ∧
      r'.val = p.remaining.val - 1 ∧
      c'.val + (2 * p.remaining.val + 1) = st.client_credits.val + (2 * r'.val + 1) := by
  by_cases hpos : 0 < p.remaining.val
  · obtain ⟨r', hr', hr'v⟩ := TableProofs.ok_of_spec (U32.sub_spec (x := p.remaining)
      (y := 1#u32) (by scalar_tac))
    obtain ⟨c', hc', hc'v⟩ := TableProofs.ok_of_spec (U64.sub_spec (x := st.client_credits)
      (y := 2#u64) (by scalar_tac))
    have hr'v' : r'.val = p.remaining.val - 1 := by simp at hr'v; omega
    have hc'v' : c'.val = st.client_credits.val - 2 := by simp at hc'v; omega
    have hgt : p.remaining > 0#u32 := by scalar_tac
    refine ⟨r', c', ?_, hr'v', by omega⟩
    unfold retry.Dns.spend
    have hne0 : p.remaining.val ≠ 0 := by omega
    simp [Array.index_mut_usize, index_ok _ _ hslotL, hpe, hgt, hr', hc', hne0]
  · have hz : p.remaining.val = 0 := by omega
    have hng : ¬ p.remaining > 0#u32 := by scalar_tac
    refine ⟨p.remaining, st.client_credits, ?_, by omega, by omega⟩
    unfold retry.Dns.spend
    simp [Array.index_mut_usize, index_ok _ _ hslotL, hpe, hng, hz]

/-- A row with a new round count and the same round entries keeps `RowOk`
when the count is 0. -/
theorem RowOk.noRound {p : Pending S A} (h : RowOk cfg p) :
    RowOk cfg { p with round_count := 0#usize } :=
  { h with roundCount := by simp, roundIndex := by simp, roundNodup := by simp }

/-- Writing a row that keeps its request, its current name and its
transmissions, with `RowOk` and the credits following its work, keeps
`Rel`; the spec's lookups change at its position only. -/
theorem rel_set_row {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (p2 : Pending S A) (hreq : p2.request = p.request) (hcur : p2.current = p.current)
    (hatt : (pendView p2).attempts = (pendView p).attempts) (hrow2 : RowOk cfg p2) (c' : U64)
    (hc : c'.val + DnsEngine.pendingCredits (pendView p) =
      st.client_credits.val + DnsEngine.pendingCredits (pendView p2)) :
    Rel cfg { st with
        client_credits := c'
        lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
      { s with lookups := s.lookups.set at'.val (pendView p2) } := by
  have hlo := h.lookupsOk
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  let R := pendView p2
  let st1 : Dns B L S A C Q P X :=
    { st with
      client_credits := c'
      lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
  have hlive1 : live st1.lookups = (live st.lookups).set at'.val p2 :=
    live_set_at hlo at'.val hat slot hslot p2
  have hR : R.attempts = s.lookups[at'.val].attempts := by rw [hsp]; exact hatt
  have hcv : currentView p2 = currentView p := by simp [currentView, hreq, hcur]
  exact
    { agrees := h.agrees, capL := h.capL, capC := h.capC, capQ := h.capQ, capA := h.capA,
      capS := h.capS, ports := h.ports, clock := h.clock, tcpWait := h.tcpWait, hold := h.hold,
      replies := h.replies, now := h.now,
      zones := h.zones, asked := h.asked, askedOne := h.askedOne, askedHandles := h.askedHandles,
      askedBelow := h.askedBelow, nextHandle := h.nextHandle, rttsOk := h.rttsOk,
      rtts := h.rtts, rttValues := h.rttValues, idle := h.idle, draws := h.draws,
      lookupsOk := ⟨hlo.count, hlo.nodup, hlo.bound⟩
      lookups := by
        show s.lookups.set at'.val R = (live st1.lookups).map pendView
        rw [hlive1, List.map_set, ← h.lookups]
      lookupCount := by
        show (s.lookups.set at'.val R).length ≤ _
        rw [List.length_set]; exact h.lookupCount
      rows := by
        intro q hq
        rw [hlive1] at hq
        rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact h.rows q hq
        · exact hrow2
      handles := by
        show ((s.lookups.set at'.val R).map (·.request.handle)).Nodup
        have : (s.lookups.set at'.val R).map (·.request.handle) =
            s.lookups.map (·.request.handle) := by
          rw [List.map_set]
          have hh : R.request.handle = (s.lookups.map (·.request.handle))[at'.val]'(by
              simpa using hlen) := by
            rw [List.getElem_map, hsp]; simp [R, pendView, hreq]
          rw [hh, List.set_getElem_self]
        rw [this]; exact h.handles
      credits := by
        show c'.val = DnsEngine.clientCredits (s.lookups.set at'.val (pendView p2))
        have hs := credits_set s.lookups at'.val hlen (pendView p2)
        rw [hsp] at hs
        rw [h.credits] at hc
        omega
      connectionCount := h.connectionCount, connections := h.connections,
      openingCount := h.openingCount, opening := h.opening
      output := by
        obtain ⟨xs, hx, hs, hlv⟩ := h.output
        have hsame : ∀ i ∈ liveSlots st.lookups,
            ((st.lookups.rows.set slot p2).val[i.val]?).map currentView =
              (st.lookups.rows.val[i.val]?).map currentView := by
          intro i _
          rw [Array.set_val_eq, List.getElem?_set]
          by_cases hi : slot.val = i.val
          · rw [← hi, hrowp]
            simp [array_length, hslotL, hcv]
          · simp [hi]
        refine ⟨xs, hx, ?_, ?_⟩
        · show s.output = xs.map (outView cfg (st.lookups.rows.set slot p2))
          rw [hs, outView_congr hsame xs hlv]
        · intro q hq
          have := hlv q hq
          cases q with
          | Query r' id' slot' opt' =>
            obtain ⟨hin, q, hq, hk⟩ := this
            refine ⟨hin, ?_⟩
            show ∃ q', (st.lookups.rows.set slot p2).val[slot'.val]? = some q' ∧ _
            rw [Array.set_val_eq, List.getElem?_set]
            by_cases hi : slot.val = slot'.val
            · rw [← hi] at hq
              rw [hrowp] at hq
              cases hq
              refine ⟨p2, by simp [← hi, array_length, hslotL], ?_⟩
              rw [hatt]; exact hk
            · exact ⟨q, by simp [hi, hq], hk⟩
          | Connect _ _ => trivial
          | Close _ => trivial
          | Failed _ _ => trivial
          | Respond _ _ => trivial
      keys := by
        show (attemptKeys (s.lookups.set at'.val R)).Nodup
        rw [attemptKeys_set_same s.lookups at'.val hlen R hR]
        exact h.keys }

/-- Emptying one row's transmissions keeps the other keys, in order. -/
theorem attemptKeys_set_nil (l : List DnsEngine.Pending) (k : Nat) (hk : k < l.length)
    (x : DnsEngine.Pending) (hx : x.attempts = []) :
    (attemptKeys (l.set k x)).Sublist (attemptKeys l) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons y ys ih =>
    cases k with
    | zero =>
      simp only [List.set_cons_zero, attemptKeys, List.flatMap_cons, hx, List.map_nil,
        List.nil_append]
      exact List.sublist_append_right _ _
    | succ k =>
      have := ih k (by simpa using hk)
      simp only [List.set_cons_succ, attemptKeys, List.flatMap_cons] at this ⊢
      exact List.Sublist.append (List.Sublist.refl _) this

/-- Writing a row with no transmission, that keeps its request and its
current name, with `RowOk` and the credits following its work, and
dropping the queued queries naming its slot (`o`) keeps `Rel` with the
spec's `clearQueries` of the old row and the lookups rewritten at its
position. -/
theorem rel_clear_row {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.lookups.count.val) (slot : Usize)
    (hslot : slot.val = (st.lookups.order.val[at'.val]'(by
      rw [array_length]; have := h.lookupsOk.count; omega)).val)
    {p : Pending S A} (hp : (live st.lookups)[at'.val]? = some p)
    (p2 : Pending S A) (hreq : p2.request = p.request) (hcur : p2.current = p.current)
    (hnone : p2.attempt_count.val = 0) (hrow2 : RowOk cfg p2) (c' : U64)
    (hc : c'.val + DnsEngine.pendingCredits (pendView p) =
      st.client_credits.val + DnsEngine.pendingCredits (pendView p2))
    (o : U16) (ho : o.val = slot.val) (q' : fictionet_core.queue.Queue (Queued B) Q)
    (hq : ∀ xs, QueueProofs.Holds st.output xs →
      QueueProofs.Holds q' (xs.filter fun y => !queryFor o y)) :
    Rel cfg { st with
        client_credits := c'
        output := q'
        lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
      { s with
        output := s.output.filter (keepQuery (pendView p))
        lookups := s.lookups.set at'.val (pendView p2) } := by
  have hlo := h.lookupsOk
  obtain ⟨hslotL, hpe, hrowp, hlen, hsp⟩ := row_at h at' hat slot hslot hp
  have hatN : at'.val < st.lookups.order.val.length := by
    rw [array_length]; have := hlo.count; omega
  have hoe : o = st.lookups.order.val[at'.val]'hatN :=
    UScalar.eq_of_val_eq (by rw [ho, hslot])
  have hls : (liveSlots st.lookups)[at'.val]? = some o := by
    rw [hoe]
    simp only [liveSlots, List.getElem?_take, hat, ↓reduceIte, List.getElem?_eq_getElem hatN]
  have hpo : st.lookups.rows.val[o.val]? = some p := by rw [ho]; exact hrowp
  let R := pendView p2
  let st1 : Dns B L S A C Q P X :=
    { st with
      client_credits := c'
      output := q'
      lookups := { st.lookups with rows := st.lookups.rows.set slot p2 } }
  have hlive1 : live st1.lookups = (live st.lookups).set at'.val p2 :=
    live_set_at hlo at'.val hat slot hslot p2
  have hRnil : R.attempts = [] := by simp [R, pendView, hnone]
  have hcv : currentView p2 = currentView p := by simp [currentView, hreq, hcur]
  obtain ⟨xs, hx, hs, hlv⟩ := h.output
  have hkeep : ∀ y ∈ xs, keepQuery (pendView p) (outView cfg st.lookups.rows y) = !queryFor o y :=
    fun y hy => keep_iff h at'.val hat hls hpo y (hlv y hy)
  have hsame : ∀ i ∈ liveSlots st.lookups,
      ((st.lookups.rows.set slot p2).val[i.val]?).map currentView =
        (st.lookups.rows.val[i.val]?).map currentView := by
    intro i _
    rw [Array.set_val_eq, List.getElem?_set]
    by_cases hi : slot.val = i.val
    · rw [← hi, hrowp]
      simp [array_length, hslotL, hcv]
    · simp [hi]
  let ys := xs.filter fun y => !queryFor o y
  have hylv : ∀ y ∈ ys, QueryLive st.lookups y := fun y hy => hlv y (List.mem_of_mem_filter hy)
  exact
    { agrees := h.agrees, capL := h.capL, capC := h.capC, capQ := h.capQ, capA := h.capA,
      capS := h.capS, ports := h.ports, clock := h.clock, tcpWait := h.tcpWait, hold := h.hold,
      replies := h.replies, now := h.now,
      zones := h.zones, asked := h.asked, askedOne := h.askedOne, askedHandles := h.askedHandles,
      askedBelow := h.askedBelow, nextHandle := h.nextHandle, rttsOk := h.rttsOk,
      rtts := h.rtts, rttValues := h.rttValues, idle := h.idle, draws := h.draws,
      lookupsOk := ⟨hlo.count, hlo.nodup, hlo.bound⟩
      lookups := by
        show s.lookups.set at'.val R = (live st1.lookups).map pendView
        rw [hlive1, List.map_set, ← h.lookups]
      lookupCount := by
        show (s.lookups.set at'.val R).length ≤ _
        rw [List.length_set]; exact h.lookupCount
      rows := by
        intro q hq
        rw [hlive1] at hq
        rcases List.mem_or_eq_of_mem_set hq with hq | rfl
        · exact h.rows q hq
        · exact hrow2
      handles := by
        show ((s.lookups.set at'.val R).map (·.request.handle)).Nodup
        have : (s.lookups.set at'.val R).map (·.request.handle) =
            s.lookups.map (·.request.handle) := by
          rw [List.map_set]
          have hh : R.request.handle = (s.lookups.map (·.request.handle))[at'.val]'(by
              simpa using hlen) := by
            rw [List.getElem_map, hsp]; simp [R, pendView, hreq]
          rw [hh, List.set_getElem_self]
        rw [this]; exact h.handles
      credits := by
        show c'.val = DnsEngine.clientCredits (s.lookups.set at'.val (pendView p2))
        have hs := credits_set s.lookups at'.val hlen (pendView p2)
        rw [hsp] at hs
        rw [h.credits] at hc
        omega
      connectionCount := h.connectionCount, connections := h.connections,
      openingCount := h.openingCount, opening := h.opening
      output := by
        refine ⟨ys, hq xs hx, ?_, ?_⟩
        · show s.output.filter (keepQuery (pendView p)) =
            ys.map (outView cfg (st.lookups.rows.set slot p2))
          rw [hs, filter_outView, outView_congr hsame ys hylv]
          congr 1
          exact List.filter_congr fun y hy => hkeep y hy
        · intro y hy
          have hyl := hylv y hy
          have hyq := (List.mem_filter.mp hy).2
          cases y with
          | Query r id x opt =>
            obtain ⟨hx', p', hp', hk⟩ := hyl
            have hxo : x.val ≠ slot.val := by
              intro e
              have : x = o := UScalar.eq_of_val_eq (by rw [e, ho])
              simp [queryFor, this] at hyq
            refine ⟨hx', p', ?_, hk⟩
            show (st.lookups.rows.set slot p2).val[x.val]? = some p'
            rw [Array.set_val_eq, List.getElem?_set]
            simp [Ne.symm hxo, hp']
          | _ => trivial
      keys := by
        show (attemptKeys (s.lookups.set at'.val R)).Nodup
        exact h.keys.sublist (attemptKeys_set_nil s.lookups at'.val hlen R hRnil) }

end DnsEngineRust

#print axioms DnsEngineRust.spend_spec
#print axioms DnsEngineRust.rel_set_row
#print axioms DnsEngineRust.rel_clear_row
