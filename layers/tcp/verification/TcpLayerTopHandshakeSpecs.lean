import TcpLayerTopAssembly
import TcpLayerDispatch

/-! # Phase 1 (`Handshake`) per-function `*_spec` lemmas and no-op steppers

Thin per-function specifications for the host-level helpers used by
`Phase1Handshake` (`find_for`, `connection`, `connect_conflicts`,
`listen_conflicts`, `owed_matches_ends`, `row_reusable`, `owe_with`,
`host_status`), using named field projections only (`s.field`, `{ s with ... }`),
plus reusable `TcpTopRel` / `OnTime` preservation for host-level events that
leave `toHostLog` and `owedQueue` unchanged (`unmatchedPath`, `unmatchedIcmp`,
`hostRefused`, `localSetting`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## Arithmetic & `Usize` helpers -/

theorem usize_max_eq : UScalar.max .Usize = Usize.max := by
  rw [Usize.max_def]
  simp only [UScalar.max]
  rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, Usize.numBits, h]

theorem mod_add_ne {cap st k len : Nat} (hst : st < cap)
    (hk : k < len) (hlen : len < cap) :
    (st + k) % cap ≠ (st + len) % cap := by
  intro heq
  have h1 : (st + k) % cap = if st + k < cap then st + k else st + k - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have h2 : (st + len) % cap = if st + len < cap then st + len else st + len - cap := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2] at heq
  split at heq <;> split at heq <;> omega

/-! ## `same_ends`, `bound_to_peer`, and `matches_peer` -/

theorem same_ends_spec (a b : conn.Ends) :
    ∃ res, same_ends a b = ok res ∧ (res = true ↔ a = b) := by
  unfold same_ends
  by_cases hp : ((a.local_port != b.local_port) || (a.remote_port != b.remote_port)) = true
  · simp only [hp, ↓reduceIte]
    have hp' : a.local_port ≠ b.local_port ∨ a.remote_port ≠ b.remote_port := by
      simpa [Bool.or_eq_true, bne_iff_ne] using hp
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    intro heq; subst heq; rcases hp' with h | h <;> exact h rfl
  · simp only [hp, ↓reduceIte]
    have hp' : a.local_port = b.local_port ∧ a.remote_port = b.remote_port := by
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hp
      exact hp
    cases a with | mk an al ar =>
    cases b with | mk bn bl br =>
    dsimp only at hp'
    obtain ⟨rfl, rfl⟩ := hp'
    cases an with
    | V4 s1 d1 =>
      cases bn with
      | V4 s2 d2 =>
        exact ⟨decide (s1 = s2) && decide (d1 = d2), rfl, by simp⟩
      | V6 _ _ =>
        exact ⟨false, rfl, by simp⟩
    | V6 s1 d1 =>
      cases bn with
      | V4 _ _ =>
        exact ⟨false, rfl, by simp⟩
      | V6 s2 d2 =>
        exact ⟨decide (s1 = s2) && decide (d1 = d2), rfl, by simp⟩

theorem bound_to_peer_spec (bd : conn.Bound) (net : fictionet_proto_tcp.segment.Network) :
    ∃ b, bound_to_peer bd net = ok b ∧
      (b = true ↔
        match bd, net with
        | .Any, _ => True
        | .V4 a, .V4 _ d => a = d
        | .V6 a, .V6 _ d => a = d
        | _, _ => False) := by
  cases bd with
  | Any => exact ⟨true, rfl, by simp⟩
  | V4 a =>
    cases net with
    | V4 _ d => exact ⟨decide (a = d), by simp [bound_to_peer], by simp⟩
    | V6 _ _ => exact ⟨false, by simp [bound_to_peer], by simp⟩
  | V6 a =>
    cases net with
    | V4 _ _ => exact ⟨false, by simp [bound_to_peer], by simp⟩
    | V6 _ d => exact ⟨decide (a = d), by simp [bound_to_peer], by simp⟩

/-- Exact spec for `Tcp.step_clock`: advances `self.clock` to `max self.clock now`. -/
theorem step_clock_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    ∃ eff : U64, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      eff.val = max s.clock.val now.val ∧
      s.clock.val ≤ eff.val ∧ now.val ≤ eff.val := by
  unfold Tcp.step_clock
  by_cases hgt : now > s.clock
  · simp only [hgt, ↓reduceIte]
    have hgtv : s.clock.val < now.val := hgt
    exact ⟨now, rfl, by omega, by omega, Nat.le_refl _⟩
  · simp only [hgt, ↓reduceIte]
    have hlev : now.val ≤ s.clock.val := by
      have : ¬ (s.clock.val < now.val) := hgt; omega
    exact ⟨s.clock, rfl, by omega, Nat.le_refl _, hlev⟩

/-- Exact predicate for `matches_peer row net sp dp = ok .Connection`. -/
def MatchesPeerConn {B E : Type} (row : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) : Prop :=
  HasFourTuple row.state ∧
  row.ends.local_port = dp ∧
  row.ends.remote_port = sp ∧
  match row.ends.network, net with
  | .V4 l r, .V4 p u => l = u ∧ r = p
  | .V6 l r, .V6 p u => l = u ∧ r = p
  | _, _ => False

/-- Exact predicate for `matches_peer row net sp dp = ok .Listener`. -/
def MatchesPeerListen {B E : Type} (row : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (dp : U16) : Prop :=
  row.state = .Listen ∧
  row.ends.local_port = dp ∧
  match row.bound, net with
  | .Any, _ => True
  | .V4 a, .V4 _ d => a = d
  | .V6 a, .V6 _ d => a = d
  | _, _ => False

theorem matches_peer_spec {B E : Type} (row : conn.Conn B E)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ m, matches_peer row net sp dp = ok m ∧
      (m = Match.Connection ↔ MatchesPeerConn row net sp dp) ∧
      (m = Match.Listener ↔ MatchesPeerListen row net dp) := by
  unfold matches_peer
  cases hst : row.incarnation.state with
  | Closed =>
    refine ⟨Match.No, by simp [matches_peer_early], ?_, ?_⟩
    · simp [MatchesPeerConn, HasFourTuple, hst]
    · simp [MatchesPeerListen, hst]
  | Listen =>
    obtain ⟨b1, hb1, hb1_iff⟩ := bound_to_peer_spec row.bound net
    simp only [bind_ok, ↓reduceIte, matches_peer_early, hb1]
    by_cases hcond : ((row.incarnation.ends.local_port = dp) && b1) = true
    · have hcond' : row.incarnation.ends.local_port = dp ∧ b1 = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        exact hcond
      refine ⟨Match.Listener, by simp [hcond], ?_, ?_⟩
      · simp [MatchesPeerConn, HasFourTuple, hst]
      · simp only [true_iff, MatchesPeerListen, hst, true_and]
        exact ⟨hcond'.1, hb1_iff.mp hcond'.2⟩
    · refine ⟨Match.No, by simp [hcond], ?_, ?_⟩
      · simp [MatchesPeerConn, HasFourTuple, hst]
      · simp only [reduceCtorEq, false_iff, MatchesPeerListen, hst, true_and]
        rintro ⟨hp, hbd⟩
        apply hcond
        simp [hp, hb1_iff.mpr hbd]
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp only [bind_ok, ↓reduceIte, matches_peer_early, Bool.false_eq_true]
    by_cases hp : ((row.incarnation.ends.local_port != dp) || (row.incarnation.ends.remote_port != sp)) = true
    · have hp' : row.incarnation.ends.local_port ≠ dp ∨ row.incarnation.ends.remote_port ≠ sp := by
        simpa [Bool.or_eq_true, bne_iff_ne] using hp
      refine ⟨Match.No, by simp [hp], ?_, ?_⟩
      · simp only [reduceCtorEq, false_iff, MatchesPeerConn, HasFourTuple, hst, true_and]
        rintro ⟨h1, h2, -⟩; rcases hp' with h | h <;> exact h (by assumption)
      · simp [MatchesPeerListen, hst]
    · have hp' : row.incarnation.ends.local_port = dp ∧ row.incarnation.ends.remote_port = sp := by
        simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at hp
        exact hp
      cases hrn : row.incarnation.ends.network with
      | V4 l r =>
        cases net with
        | V4 p u =>
          by_cases he : ((l = u) && (r = p)) = true
          · have he' : l = u ∧ r = p := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at he
              exact he
            refine ⟨Match.Connection, by simp [hp, hrn, he], ?_, ?_⟩
            · simp [MatchesPeerConn, HasFourTuple, hst, hp'.1, hp'.2, hrn, he'.1, he'.2]
            · simp [MatchesPeerListen, hst]
          · refine ⟨Match.No, by simp [hp, hrn, he], ?_, ?_⟩
            · simp only [reduceCtorEq, false_iff, MatchesPeerConn, HasFourTuple, hst, hrn, true_and]
              rintro ⟨-, -, h1, h2⟩; exact he (by simp [h1, h2])
            · simp [MatchesPeerListen, hst]
        | V6 _ _ =>
          refine ⟨Match.No, by simp [hp, hrn], ?_, ?_⟩
          · simp [MatchesPeerConn, hrn]
          · simp [MatchesPeerListen, hst]
      | V6 l r =>
        cases net with
        | V4 _ _ =>
          refine ⟨Match.No, by simp [hp, hrn], ?_, ?_⟩
          · simp [MatchesPeerConn, hrn]
          · simp [MatchesPeerListen, hst]
        | V6 p u =>
          by_cases he : ((l = u) && (r = p)) = true
          · have he' : l = u ∧ r = p := by
              simp only [Bool.and_eq_true, decide_eq_true_eq] at he
              exact he
            refine ⟨Match.Connection, by simp [hp, hrn, he], ?_, ?_⟩
            · simp [MatchesPeerConn, HasFourTuple, hst, hp'.1, hp'.2, hrn, he'.1, he'.2]
            · simp [MatchesPeerListen, hst]
          · refine ⟨Match.No, by simp [hp, hrn, he], ?_, ?_⟩
            · simp only [reduceCtorEq, false_iff, MatchesPeerConn, HasFourTuple, hst, hrn, true_and]
              rintro ⟨-, -, h1, h2⟩; exact he (by simp [h1, h2])
            · simp [MatchesPeerListen, hst]

/-! ## `Tcp.find_for` -/

private theorem find_for_loop_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize)
    (fuel : Nat) (listener at_ : Usize)
    (hfuel : count.val - at_.val ≤ fuel)
    (hlis_bound : listener = count ∨
      (listener.val < at_.val ∧ listener.val < count.val ∧
        ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t listener = ok (some r) ∧
          MatchesPeerListen r net dp))
    (hno_conn : ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
      ¬ MatchesPeerConn r net sp dp)
    (hno_lis : listener = count → ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
      ¬ MatchesPeerListen r net dp) :
    ∃ res, Tcp.find_for_loop mem t net sp dp count listener at_ = ok res ∧
      (∀ i, res = some i → i.val < count.val ∧
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (some row) ∧
          (MatchesPeerConn row net sp dp ∨
            (MatchesPeerListen row net dp ∧
              ∀ j : Usize, j.val < count.val → ∀ r',
                mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r') →
                ¬ MatchesPeerConn r' net sp dp))) ∧
      (res = none →
        ∀ j : Usize, j.val < count.val → ∀ r,
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
          ¬ MatchesPeerConn r net sp dp ∧ ¬ MatchesPeerListen r net dp) := by
  induction fuel generalizing listener at_ with
  | zero =>
    unfold Tcp.find_for_loop
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    have hat_ge : count.val ≤ at_.val := by have : ¬ (at_.val < count.val) := hge; omega
    rcases hlis_bound with rfl | ⟨_, hlt, r, hr, hml⟩
    · simp only [lt_irrefl, ↓reduceIte]
      exact ⟨none, rfl, (fun _ h => by cases h), (fun _ j hj r' hr' =>
        ⟨hno_conn j (by omega) r' hr', hno_lis rfl j (by omega) r' hr'⟩)⟩
    · have hlt' : listener < count := hlt
      simp only [hlt', ↓reduceIte]
      refine ⟨some listener, rfl, fun i hi => ?_, (fun h => by cases h)⟩
      obtain rfl := Option.some.inj hi
      exact ⟨hlt, r, hr, Or.inr ⟨hml, fun j hj r' hr' => hno_conn j (by omega) r' hr'⟩⟩
  | succ fuel ih =>
    unfold Tcp.find_for_loop
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at_.val < count.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at_
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
        (by have := count.hBounds; simp; scalar_tac))
      have hat1_eq : at1.val = at_.val + 1 := by simpa using hat1v
      cases o with
      | none =>
        dsimp only
        rw [hat1, bind_ok]
        apply ih listener at1 (by omega)
        · rcases hlis_bound with h | ⟨h1, h2, h3⟩
          · exact Or.inl h
          · exact Or.inr ⟨by omega, h2, h3⟩
        · intro j hj r hr
          by_cases hja : j.val < at_.val
          · exact hno_conn j hja r hr
          · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
            subst hjeq; rw [ho] at hr; cases ok_inj hr
        · intro hlc j hj r hr
          by_cases hja : j.val < at_.val
          · exact hno_lis hlc j hja r hr
          · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
            subst hjeq; rw [ho] at hr; cases ok_inj hr
      | some row =>
        dsimp only
        obtain ⟨m, hm, hm_conn, hm_lis⟩ := matches_peer_spec row net sp dp
        rw [hm, bind_ok]
        cases m with
        | Connection =>
          refine ⟨some at_, rfl, fun i hi => ?_, (fun h => by cases h)⟩
          obtain rfl := Option.some.inj hi
          exact ⟨hat_lt, row, ho, Or.inl (hm_conn.mp rfl)⟩
        | Listener =>
          have hnc : ¬ MatchesPeerConn row net sp dp := by
            rw [← hm_conn]; simp
          have hml : MatchesPeerListen row net dp := hm_lis.mp rfl
          let listener1 : Usize := if listener = count then at_ else listener
          have hcond : (if listener = count then ok at_ else ok listener) = ok listener1 := by
            simp only [listener1]; split <;> rfl
          rw [hcond, bind_ok, hat1, bind_ok]
          apply ih listener1 at1 (by omega)
          · by_cases hlc : listener = count
            · right; simp only [listener1, hlc, ↓reduceIte]
              exact ⟨by omega, hat_lt, row, ho, hml⟩
            · rcases hlis_bound with h | ⟨h1, h2, h3⟩
              · exact absurd h hlc
              · right; simp only [listener1, hlc, ↓reduceIte]
                exact ⟨by omega, h2, h3⟩
          · intro j hj r hr
            by_cases hja : j.val < at_.val
            · exact hno_conn j hja r hr
            · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
              exact hnc
          · intro hl1
            exfalso
            by_cases hlc : listener = count
            · simp only [listener1, hlc, ↓reduceIte] at hl1
              have : at_.val = count.val := congrArg UScalar.val hl1
              omega
            · simp only [listener1, hlc, ↓reduceIte] at hl1
        | No =>
          have hnc : ¬ MatchesPeerConn row net sp dp := by rw [← hm_conn]; simp
          have hnl : ¬ MatchesPeerListen row net dp := by rw [← hm_lis]; simp
          rw [hat1, bind_ok]
          apply ih listener at1 (by omega)
          · rcases hlis_bound with h | ⟨h1, h2, h3⟩
            · exact Or.inl h
            · exact Or.inr ⟨by omega, h2, h3⟩
          · intro j hj r hr
            by_cases hja : j.val < at_.val
            · exact hno_conn j hja r hr
            · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
              exact hnc
          · intro hlc j hj r hr
            by_cases hja : j.val < at_.val
            · exact hno_lis hlc j hja r hr
            · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
              exact hnl
    · simp only [hlt, ↓reduceIte]
      have hat_ge : count.val ≤ at_.val := by have : ¬ (at_.val < count.val) := hlt; omega
      rcases hlis_bound with rfl | ⟨_, hlt_l, r, hr, hml⟩
      · simp only [lt_irrefl, ↓reduceIte]
        exact ⟨none, rfl, (fun _ h => by cases h), (fun _ j hj r' hr' =>
          ⟨hno_conn j (by omega) r' hr', hno_lis rfl j (by omega) r' hr'⟩)⟩
      · have hlt' : listener < count := hlt_l
        simp only [hlt', ↓reduceIte]
        refine ⟨some listener, rfl, fun i hi => ?_, (fun h => by cases h)⟩
        obtain rfl := Option.some.inj hi
        exact ⟨hlt_l, r, hr, Or.inr ⟨hml, fun j hj r' hr' => hno_conn j (by omega) r' hr'⟩⟩

theorem find_for_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) :
    ∃ res, Tcp.find_for mem s net sp dp = ok res ∧
      (∀ i, res = some i →
        ∃ row, SlotSome mem s i row ∧
          (MatchesPeerConn row net sp dp ∨
            (MatchesPeerListen row net dp ∧
              ∀ j r', SlotSome mem s j r' → ¬ MatchesPeerConn r' net sp dp))) ∧
      (res = none →
        ∀ j r, SlotSome mem s j r →
          ¬ MatchesPeerConn r net sp dp ∧ ¬ MatchesPeerListen r net dp) := by
  unfold Tcp.find_for
  rw [hcnt, bind_ok]
  obtain ⟨res, hres, hsome, hnone⟩ := find_for_loop_spec hRows s.rows net sp dp count
    count.val count 0#usize (by simp) (Or.inl rfl)
    (fun _ hj => by simp at hj) (fun _ _ hj => by simp at hj)
  refine ⟨res, hres, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi_lt, row, hrow, hmatch⟩ := hsome i hi
    refine ⟨row, ⟨count, hcnt, hi_lt, hrow⟩, ?_⟩
    rcases hmatch with hc | ⟨hl, hnoc⟩
    · exact Or.inl hc
    · refine Or.inr ⟨hl, fun j r' ⟨n, hn, hj_lt, hr'⟩ => ?_⟩
      rw [hcnt] at hn; obtain rfl := ok_inj hn
      exact hnoc j hj_lt r' hr'
  · intro hn j r ⟨n, hcn, hj_lt, hr⟩
    rw [hcnt] at hcn; obtain rfl := ok_inj hcn
    exact hnone hn j hj_lt r hr

/-! ## `Tcp.connection` -/

private theorem matches_row_conn_spec {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    ∃ m, matches_row row ends = ok m ∧
      (m = Match.Connection ↔ HasFourTuple row.incarnation.state ∧ row.incarnation.ends = ends) := by
  unfold matches_row
  cases hst : row.incarnation.state with
  | Closed =>
    exact ⟨Match.No, by simp, by simp [HasFourTuple, hst]⟩
  | Listen =>
    obtain ⟨b1, hb1⟩ : ∃ b1, bound_to row.bound ends.network = ok b1 := by
      unfold bound_to
      cases row.bound <;> cases ends.network <;> exact ⟨_, rfl⟩
    cases hcond : (decide (row.incarnation.ends.local_port = ends.local_port) && b1) with
    | true =>
      exact ⟨Match.Listener, by simp only [hb1, bind_ok, hcond, ↓reduceIte]; rfl, by simp [HasFourTuple, hst]⟩
    | false =>
      exact ⟨Match.No, by simp only [hb1, bind_ok, hcond, Bool.false_eq_true, ↓reduceIte]; rfl, by simp [HasFourTuple, hst]⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    obtain ⟨b, hb, hb_iff⟩ := same_ends_spec row.incarnation.ends ends
    cases b with
    | true =>
      exact ⟨Match.Connection, by simp [hb], by simp [HasFourTuple, hst, hb_iff.mp rfl]⟩
    | false =>
      refine ⟨Match.No, by simp [hb], ?_⟩
      simp only [reduceCtorEq, false_iff, HasFourTuple, hst, true_and]
      intro heq; have := hb_iff.mpr heq; cases this

private theorem connection_loop_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (ends : conn.Ends) (count : Usize) (fuel : Nat) (at_ : Usize)
    (hfuel : count.val - at_.val ≤ fuel)
    (hprev : ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
      ¬ (HasFourTuple r.state ∧ r.ends = ends)) :
    ∃ res, Tcp.connection_loop mem t ends count at_ = ok res ∧
      (∀ i, res = some i → i.val < count.val ∧
        ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t i = ok (some row) ∧
          HasFourTuple row.state ∧ row.ends = ends) ∧
      (res = none → ∀ j : Usize, j.val < count.val → ∀ r,
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
        ¬ (HasFourTuple r.state ∧ r.ends = ends)) := by
  induction fuel generalizing at_ with
  | zero =>
    unfold Tcp.connection_loop
    have hge : ¬ (at_ < count) := fun h => by have : at_.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    have hat_ge : count.val ≤ at_.val := by have : ¬ (at_.val < count.val) := hge; omega
    exact ⟨none, rfl, (fun _ h => by cases h), (fun _ j hj r hr => hprev j (by omega) r hr)⟩
  | succ fuel ih =>
    unfold Tcp.connection_loop
    by_cases hlt : at_ < count
    · simp only [hlt, ↓reduceIte]
      have hat_lt : at_.val < count.val := hlt
      obtain ⟨o, _, ho, -⟩ := hRows.1 t at_
      rw [ho, bind_ok]
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
        (by have := count.hBounds; simp; scalar_tac))
      have hat1_eq : at1.val = at_.val + 1 := by simpa using hat1v
      cases o with
      | none =>
        dsimp only; rw [hat1, bind_ok]
        apply ih at1 (by omega)
        intro j hj r hr
        by_cases hja : j.val < at_.val
        · exact hprev j hja r hr
        · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
          subst hjeq; rw [ho] at hr; cases ok_inj hr
      | some row =>
        dsimp only
        obtain ⟨m, hm, hm_iff⟩ := matches_row_conn_spec row ends
        rw [hm, bind_ok]
        cases m with
        | Connection =>
          simp only [bind_ok, ↓reduceIte]
          refine ⟨some at_, rfl, fun i hi => ?_, (fun h => by cases h)⟩
          obtain rfl := Option.some.inj hi
          exact ⟨hat_lt, row, ho, hm_iff.mp rfl⟩
        | Listener | No =>
          have hnc : ¬ (HasFourTuple row.state ∧ row.ends = ends) := by
            rw [← hm_iff]; simp
          simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hat1]
          apply ih at1 (by omega)
          intro j hj r hr
          by_cases hja : j.val < at_.val
          · exact hprev j hja r hr
          · have hjeq : j = at_ := UScalar.eq_of_val_eq (by omega)
            subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
            exact hnc
    · simp only [hlt, ↓reduceIte]
      have hat_ge : count.val ≤ at_.val := by have : ¬ (at_.val < count.val) := hlt; omega
      exact ⟨none, rfl, (fun _ h => by cases h), (fun _ j hj r hr => hprev j (by omega) r hr)⟩

theorem connection_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (ends : conn.Ends) :
    ∃ res, Tcp.connection mem s ends = ok res ∧
      (∀ i, res = some i → ∃ row, SlotSome mem s i row ∧
        HasFourTuple row.state ∧ row.ends = ends) ∧
      (res = none → ∀ j r, SlotSome mem s j r →
        ¬ (HasFourTuple r.state ∧ r.ends = ends)) := by
  unfold Tcp.connection
  rw [hcnt, bind_ok]
  obtain ⟨res, hres, hsome, hnone⟩ := connection_loop_spec hRows s.rows ends count count.val 0#usize
    (by simp) (fun _ hj => by simp at hj)
  refine ⟨res, hres, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi_lt, row, hrow, hft, heq⟩ := hsome i hi
    exact ⟨row, ⟨count, hcnt, hi_lt, hrow⟩, hft, heq⟩
  · intro hn j r ⟨n, hcn, hj_lt, hr⟩
    rw [hcnt] at hcn; obtain rfl := ok_inj hcn
    exact hnone hn j hj_lt r hr

/-! ## `Tcp.connect_conflicts` and `Tcp.listen_conflicts` -/

private theorem connect_conflicts_loop_spec {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (skip : Usize) (ends : conn.Ends) (count : Usize) (fuel : Nat) (i : Usize)
    (hfuel : count.val - i.val ≤ fuel)
    (hprev : ∀ j : Usize, j.val < i.val → j ≠ skip → ∀ r,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
      ¬ (HasFourTuple r.incarnation.state ∧ r.incarnation.ends = ends)) :
    ∃ b, Tcp.connect_conflicts_loop mem t skip ends count i = ok b ∧
      (b = true ↔ ∃ j : Usize, j.val < count.val ∧ j ≠ skip ∧
        ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) ∧
          HasFourTuple r.incarnation.state ∧ r.incarnation.ends = ends) := by
  induction fuel generalizing i with
  | zero =>
    unfold Tcp.connect_conflicts_loop
    have hge : ¬ (i < count) := fun h => by have : i.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    have hi_ge : count.val ≤ i.val := by have : ¬ (i.val < count.val) := hge; omega
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hne r hr hc1 hc2; exact hprev j (by omega) hne r hr ⟨hc1, hc2⟩
  | succ fuel ih =>
    unfold Tcp.connect_conflicts_loop
    by_cases hlt : i < count
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < count.val := hlt
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by have := count.hBounds; simp; scalar_tac))
      have hi1_eq : i1.val = i.val + 1 := by simpa using hi1v
      by_cases hne : (i != skip) = true
      · simp only [hne, ↓reduceIte]
        have hne' : i ≠ skip := by simpa [bne_iff_ne] using hne
        obtain ⟨o, _, ho, -⟩ := hRows.1 t i
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only; rw [hi1, bind_ok]
          apply ih i1 (by omega)
          intro j hj hjs r hr
          by_cases hji : j.val < i.val
          · exact hprev j hji hjs r hr
          · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
            subst hjeq; rw [ho] at hr; cases ok_inj hr
        | some row =>
          dsimp only
          obtain ⟨b1, hb1, hb1_iff⟩ := same_ends_spec row.incarnation.ends ends
          cases hst : row.incarnation.state with
          | Closed | Listen =>
            simp only [bind_ok, hb1, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hi1]
            apply ih i1 (by omega)
            intro j hj hjs r hr
            by_cases hji : j.val < i.val
            · exact hprev j hji hjs r hr
            · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
              rintro ⟨hft, -⟩; rw [hst] at hft; exact False.elim hft
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            simp only [bind_ok, hb1, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and]
            cases b1 with
            | true =>
              simp only [↓reduceIte]
              refine ⟨true, rfl, ?_⟩
              simp only [true_iff]
              exact ⟨i, hi_lt, hne', row, ho, by simp [HasFourTuple, hst], hb1_iff.mp rfl⟩
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
              apply ih i1 (by omega)
              intro j hj hjs r hr
              by_cases hji : j.val < i.val
              · exact hprev j hji hjs r hr
              · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
                subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
                rintro ⟨-, heq⟩; have := hb1_iff.mpr heq; cases this
      · simp only [hne, ↓reduceIte, hi1, bind_ok]
        have heq_skip : i = skip := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        apply ih i1 (by omega)
        intro j hj hjs r hr
        by_cases hji : j.val < i.val
        · exact hprev j hji hjs r hr
        · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
          exact absurd (hjeq.trans heq_skip) hjs
    · simp only [hlt, ↓reduceIte]
      have hi_ge : count.val ≤ i.val := by have : ¬ (i.val < count.val) := hlt; omega
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj hne r hr hc1 hc2; exact hprev j (by omega) hne r hr ⟨hc1, hc2⟩

theorem connect_conflicts_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (skip : Usize) (ends : conn.Ends) :
    ∃ b, Tcp.connect_conflicts mem s skip ends = ok b ∧
      (b = true ↔ ∃ j r, j ≠ skip ∧ SlotSome mem s j r ∧ HasFourTuple r.state ∧ r.ends = ends) := by
  unfold Tcp.connect_conflicts
  rw [hcnt, bind_ok]
  obtain ⟨b, hb, hiff⟩ := connect_conflicts_loop_spec hRows s.rows skip ends count count.val 0#usize
    (by simp) (fun _ hj => by simp at hj)
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨j, hj, hne, r, hr, hft, heq⟩
    exact ⟨j, r, hne, ⟨count, hcnt, hj, hr⟩, hft, heq⟩
  · rintro ⟨j, r, hne, ⟨n, hn, hj, hr⟩, hft, heq⟩
    rw [hcnt] at hn; obtain rfl := ok_inj hn
    exact ⟨j, hj, hne, r, hr, hft, heq⟩

private theorem row_listen_conflicts_spec {B E : Type} (row : conn.Conn B E)
    (port : U16) (bound : conn.Bound) :
    ∃ b, row_listen_conflicts row port bound = ok b ∧
      (b = true ↔ row.incarnation.state = .Listen ∧ row.incarnation.ends.local_port = port ∧
        bounds_overlap row.bound bound = ok true) := by
  unfold row_listen_conflicts
  by_cases hp : (row.incarnation.ends.local_port != port) = true
  · simp only [hp, ↓reduceIte]
    have hp' : row.incarnation.ends.local_port ≠ port := by simpa [bne_iff_ne] using hp
    exact ⟨false, rfl, by simp [hp']⟩
  · simp only [hp, ↓reduceIte]
    have hp' : row.incarnation.ends.local_port = port := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hp)
    cases hst : row.incarnation.state with
    | Listen =>
      have hov : ∃ b, bounds_overlap row.bound bound = ok b := by
        unfold bounds_overlap
        cases row.bound <;> cases bound <;> exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hov
      refine ⟨b, hb, ?_⟩
      simp only [hp', true_and, hb, ok.injEq]
    | Closed | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      exact ⟨false, rfl, by simp [hst]⟩

private theorem listen_conflicts_loop_spec {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (t : Rw) (skip : Usize) (port : U16) (bound : conn.Bound) (count : Usize)
    (fuel : Nat) (i : Usize) (hfuel : count.val - i.val ≤ fuel)
    (hprev : ∀ j : Usize, j.val < i.val → j ≠ skip → ∀ r,
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) →
      ¬ (r.state = .Listen ∧ r.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true)) :
    ∃ b, Tcp.listen_conflicts_loop mem t skip port bound count i = ok b ∧
      (b = true ↔ ∃ j : Usize, j.val < count.val ∧ j ≠ skip ∧
        ∃ r, mem.fictionet_corelayerRowsSelf_RowsConnInst.row t j = ok (some r) ∧
          r.state = .Listen ∧ r.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true) := by
  induction fuel generalizing i with
  | zero =>
    unfold Tcp.listen_conflicts_loop
    have hge : ¬ (i < count) := fun h => by have : i.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    have hi_ge : count.val ≤ i.val := by have : ¬ (i.val < count.val) := hge; omega
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hne r hr hc1 hc2 hc3; exact hprev j (by omega) hne r hr ⟨hc1, hc2, hc3⟩
  | succ fuel ih =>
    unfold Tcp.listen_conflicts_loop
    by_cases hlt : i < count
    · simp only [hlt, ↓reduceIte]
      have hi_lt : i.val < count.val := hlt
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
        (by have := count.hBounds; simp; scalar_tac))
      have hi1_eq : i1.val = i.val + 1 := by simpa using hi1v
      by_cases hne : (i != skip) = true
      · simp only [hne, ↓reduceIte]
        have hne' : i ≠ skip := by simpa [bne_iff_ne] using hne
        obtain ⟨o, _, ho, -⟩ := hRows.1 t i
        rw [ho, bind_ok]
        cases o with
        | none =>
          dsimp only; rw [hi1, bind_ok]
          apply ih i1 (by omega)
          intro j hj hjs r hr
          by_cases hji : j.val < i.val
          · exact hprev j hji hjs r hr
          · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
            subst hjeq; rw [ho] at hr; cases ok_inj hr
        | some row =>
          dsimp only
          obtain ⟨b, hb, hb_iff⟩ := row_listen_conflicts_spec row port bound
          rw [hb, bind_ok]
          cases b with
          | true =>
            simp only [↓reduceIte]
            refine ⟨true, rfl, ?_⟩
            simp only [true_iff]
            exact ⟨i, hi_lt, hne', row, ho, hb_iff.mp rfl⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
            apply ih i1 (by omega)
            intro j hj hjs r hr
            by_cases hji : j.val < i.val
            · exact hprev j hji hjs r hr
            · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
              subst hjeq; rw [ho] at hr; obtain rfl := Option.some.inj (ok_inj hr)
              intro hc; have := hb_iff.mpr hc; cases this
      · simp only [hne, ↓reduceIte, hi1, bind_ok]
        have heq_skip : i = skip := UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
        apply ih i1 (by omega)
        intro j hj hjs r hr
        by_cases hji : j.val < i.val
        · exact hprev j hji hjs r hr
        · have hjeq : j = i := UScalar.eq_of_val_eq (by omega)
          exact absurd (hjeq.trans heq_skip) hjs
    · simp only [hlt, ↓reduceIte]
      have hi_ge : count.val ≤ i.val := by have : ¬ (i.val < count.val) := hlt; omega
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj hne r hr hc1 hc2 hc3; exact hprev j (by omega) hne r hr ⟨hc1, hc2, hc3⟩

theorem listen_conflicts_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok count)
    (skip : Usize) (port : U16) (bound : conn.Bound) :
    ∃ b, Tcp.listen_conflicts mem s skip port bound = ok b ∧
      (b = true ↔ ∃ j r, j ≠ skip ∧ SlotSome mem s j r ∧
        r.state = .Listen ∧ r.ends.local_port = port ∧ bounds_overlap r.bound bound = ok true) := by
  unfold Tcp.listen_conflicts
  rw [hcnt, bind_ok]
  obtain ⟨b, hb, hiff⟩ := listen_conflicts_loop_spec hRows s.rows skip port bound count count.val 0#usize
    (by simp) (fun _ hj => by simp at hj)
  refine ⟨b, hb, hiff.trans ?_⟩
  constructor
  · rintro ⟨j, hj, hne, r, hr, hst, hp, hov⟩
    exact ⟨j, r, hne, ⟨count, hcnt, hj, hr⟩, hst, hp, hov⟩
  · rintro ⟨j, r, hne, ⟨n, hn, hj, hr⟩, hst, hp, hov⟩
    rw [hcnt] at hn; obtain rfl := ok_inj hn
    exact ⟨j, hj, hne, r, hr, hst, hp, hov⟩

/-! ## `Tcp.row_reusable`, `Tcp.owed_matches_ends`, `Tcp.owe_with`, `Tcp.host_status` -/

theorem row_reusable_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    ∃ b, Tcp.row_reusable mem s at_ = ok b ∧
      (b = true ↔ ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) ∧
        row.generation ≠ core.num.U64.MAX ∧
        row.reports.pending = false ∧
        (row.reset ≠ conn.Reset.None → s.owed_len.val < ((owedLaw laws).view s.owed).length)) := by
  unfold Tcp.row_reusable
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows at_
  rw [ho, bind_ok]
  cases o with
  | none =>
    exact ⟨false, rfl, by simp⟩
  | some row =>
    dsimp only
    by_cases hbad : ((row.generation = core.num.U64.MAX) || row.reports.pending) = true
    · simp only [hbad, ↓reduceIte]
      have hbad' : row.generation = core.num.U64.MAX ∨ row.reports.pending = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        exact hbad
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro r' hr' hgen hrep _
      obtain rfl := Option.some.inj (ok_inj hr')
      rcases hbad' with h | h
      · exact hgen h
      · rw [h] at hrep; cases hrep
    · simp only [hbad, ↓reduceIte]
      have hok_gr : row.generation ≠ core.num.U64.MAX ∧ row.reports.pending = false := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hbad
        exact hbad
      have has_o := (owedLaw laws).as_ref s.owed
      cases hrst : row.reset with
      | None =>
        simp only [bind_ok, has_o, not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨true, rfl, by
          simp only [true_iff]
          exact ⟨row, rfl, hok_gr.1, hok_gr.2, fun h => False.elim (h hrst)⟩⟩
      | Owed _ _ _ _ =>
        simp only [bind_ok, has_o, Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and]
        by_cases hfull : s.owed_len >= Slice.len ((owedLaw laws).view s.owed)
        · simp only [hfull, decide_true, ↓reduceIte]
          have hge : ((owedLaw laws).view s.owed).length ≤ s.owed_len.val := by
            have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hfull
            rwa [Slice.len_val] at this
          refine ⟨false, rfl, ?_⟩
          simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
          intro r' hr' _ _ hlt
          obtain rfl := Option.some.inj (ok_inj hr')
          have := hlt (by simp [hrst]); omega
        · simp only [hfull, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hlt : s.owed_len.val < ((owedLaw laws).view s.owed).length := by
            have : ¬ ((Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val) := hfull
            rw [Slice.len_val] at this; omega
          exact ⟨true, rfl, by
            simp only [true_iff]
            exact ⟨row, rfl, hok_gr.1, hok_gr.2, fun _ => hlt⟩⟩

private theorem owed_matches_ends_loop_spec (ends : conn.Ends) (places : Slice Owed)
    (size limit : Usize) (hsize : size.val = places.length) (hsize_ok : size.val ≤ Usize.max / 2)
    (hlim : limit.val ≤ size.val) (fuel : Nat) (at_ seen : Usize)
    (hfuel : limit.val - seen.val ≤ fuel) (hat : at_.val < size.val) :
    ∃ b, Tcp.owed_matches_ends_loop ends places size at_ seen limit = ok b := by
  induction fuel generalizing at_ seen with
  | zero =>
    unfold Tcp.owed_matches_ends_loop
    have hge : ¬ (seen < limit) := fun h => by have : seen.val < limit.val := h; omega
    exact ⟨false, by simp [hge]⟩
  | succ fuel ih =>
    unfold Tcp.owed_matches_ends_loop
    by_cases hlt : seen < limit
    · simp only [hlt, ↓reduceIte]
      have hs_lt : seen.val < limit.val := hlt
      have hsize_pos : 0 < size.val := by omega
      obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec places at_ (by rw [← hsize]; exact hat))
      rw [ho, bind_ok]
      obtain ⟨b, hb, -⟩ := same_ends_spec o.ends ends
      rw [hb, bind_ok]
      cases b with
      | true => exact ⟨true, by simp⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
          (by rw [usize_max_eq]; simp; omega))
        have hafter : ∃ a1, after at_ size = ok a1 ∧ a1.val < size.val := by
          unfold after; rw [hn1, bind_ok]
          by_cases hlt' : n1 < size
          · exact ⟨n1, by simp [hlt'], hlt'⟩
          · exact ⟨0#usize, by simp [hlt'], by simpa using hsize_pos⟩
        obtain ⟨a1, ha1, ha1_lt⟩ := hafter
        obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize)
          (by rw [usize_max_eq]; simp; omega))
        rw [ha1, bind_ok, hs1, bind_ok]
        exact ih a1 s1 (by simp at hs1v; omega) ha1_lt
    · exact ⟨false, by simp [hlt]⟩

theorem owed_matches_ends_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2) :
    ∃ b, Tcp.owed_matches_ends mem s ends = ok b := by
  unfold Tcp.owed_matches_ends
  rw [(owedLaw laws).as_ref, bind_ok]
  let places := (owedLaw laws).view s.owed
  by_cases hz : Slice.len places = 0#usize
  · exact ⟨false, by simp [places, hz]⟩
  · simp only [places, hz, ↓reduceIte]
    have hpos : 0 < places.length := by
      have hne : (Slice.len places).val ≠ 0 := fun h0 => hz (UScalar.eq_of_val_eq (by simpa using h0))
      rw [Slice.len_val] at hne; omega
    let at0 : Usize := if s.owed_start < Slice.len places then s.owed_start else 0#usize
    have hat0_eq : (if s.owed_start < Slice.len places then ok s.owed_start else ok 0#usize) = ok at0 := by
      simp only [at0]; split <;> rfl
    have hat0_lt : at0.val < (Slice.len places).val := by
      simp only [at0]; split
      · assumption
      · rw [Slice.len_val]; simp; exact hpos
    let lim : Usize := if s.owed_len < Slice.len places then s.owed_len else Slice.len places
    have hlim_eq : (if s.owed_len < Slice.len places then ok s.owed_len else ok (Slice.len places)) = ok lim := by
      simp only [lim]; split <;> rfl
    have hlim_le : lim.val ≤ (Slice.len places).val := by
      simp only [lim]; split
      · rename_i h; have : s.owed_len.val < (Slice.len places).val := h; omega
      · exact Nat.le_refl _
    rw [hat0_eq, bind_ok, hlim_eq, bind_ok]
    exact owed_matches_ends_loop_spec ends places (Slice.len places) lim
      (Slice.len_val places) (by rw [Slice.len_val]; exact hcap_ok) hlim_le
      lim.val at0 0#usize (by simp) hat0_lt

theorem owe_with_ts_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32) :
    ∃ s', Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s' ∧
      s'.rows = s.rows ∧ s'.key = s.key ∧ s'.turn = s.turn ∧
      s'.prepared = s.prepared ∧ s'.built = s.built ∧
      s'.reports_owed = s.reports_owed ∧ s'.advice_owed = s.advice_owed ∧
      s'.deferred_mask = s.deferred_mask ∧
      s'.deferred_at = s.deferred_at ∧ s'.owed_start = s.owed_start ∧
      ((owedLaw laws).view s'.owed).length = ((owedLaw laws).view s.owed).length ∧
      (reply = .None → s'.owed_len = s.owed_len ∧ (owedLaw laws).view s'.owed = (owedLaw laws).view s.owed) ∧
      (reply ≠ .None →
        s'.owed_len.val = s.owed_len.val + 1 ∧
        let cap := ((owedLaw laws).view s.owed).length
        let atIdx := (s.owed_start.val + s.owed_len.val) % cap
        (∀ k, k < s.owed_len.val →
          ((owedLaw laws).view s'.owed).val[(s.owed_start.val + k) % cap]? =
            ((owedLaw laws).view s.owed).val[(s.owed_start.val + k) % cap]?) ∧
        ∃ item : Owed,
          ((owedLaw laws).view s'.owed).val[atIdx]? = some item ∧
          item.ends = ends ∧ item.tos = tos ∧ item.hop_limit = hop ∧
          item.ts_present = ts_present ∧ item.ts_val = ts_val ∧ item.ts_ecr = ts_ecr ∧
          (match reply with
           | .None => False
           | .Reset sq => item.seq = sq ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
           | .ResetAck ak => item.seq = 0#u32 ∧ item.ack = ak ∧ item.flags = (arrive.RST ||| arrive.ACK))) := by
  unfold Tcp.owe_with_ts
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  rw [hmut, bind_ok]
  simp only [uncurry]
  have hnot_full : ¬ (s.owed_len >= Slice.len ((owedLaw laws).view s.owed)) := by
    intro hge; have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ s.owed_len.val := hge
    rw [Slice.len_val] at this; omega
  simp only [hnot_full, ↓reduceIte]
  have hcap_len : (Slice.len ((owedLaw laws).view s.owed)).val = ((owedLaw laws).view s.owed).length :=
    Slice.len_val _
  cases reply with
  | None =>
    dsimp only
    refine ⟨{ s with owed := back ((owedLaw laws).view s.owed) }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hback _ rfl], (fun _ => ⟨rfl, hback _ rfl⟩), (fun h => absurd rfl h)⟩
  | Reset sq =>
    dsimp only
    obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len)
      (by rw [usize_max_eq]; omega))
    have hmod : ∃ at1, (if at0 >= Slice.len ((owedLaw laws).view s.owed) then
          at0 - Slice.len ((owedLaw laws).view s.owed) else ok at0) = ok at1 ∧
        at1.val = (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length ∧
        at1.val < ((owedLaw laws).view s.owed).length := by
      by_cases hge : at0 >= Slice.len ((owedLaw laws).view s.owed)
      · simp only [hge, ↓reduceIte]
        have hge' : ((owedLaw laws).view s.owed).length ≤ at0.val := by
          have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ at0.val := hge
          omega
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.sub_spec (x := at0)
          (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
        refine ⟨at1, hat1, ?_, ?_⟩
        · have hat1_eq : at1.val = at0.val - ((owedLaw laws).view s.owed).length := by
            rw [hat1v.1, hcap_len]
          rw [hat1_eq, hat0v, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        · have hat1_eq : at1.val = at0.val - ((owedLaw laws).view s.owed).length := by
            rw [hat1v.1, hcap_len]
          omega
      · simp only [hge, ↓reduceIte]
        have hlt' : at0.val < ((owedLaw laws).view s.owed).length := by
          have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at0.val := hge
          omega
        exact ⟨at0, rfl, by rw [hat0v, Nat.mod_eq_of_lt (by omega)], hlt'⟩
    obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
    let item : Owed :=
      { ends := ends, seq := sq, ack := 0#u32, flags := arrive.RST, tos := tos, hop_limit := hop,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
    obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
      (by rw [usize_max_eq]; simp; omega))
    rw [hat0, bind_ok, hat1, bind_ok, hp1, bind_ok, hlen1, bind_ok]
    have hplen : p1.length = ((owedLaw laws).view s.owed).length := by simp [Slice.length, hp1v]
    have hv : (owedLaw laws).view (back p1) = p1 := hback p1 hplen
    have hvp : ((owedLaw laws).view (back p1)).val = ((owedLaw laws).view s.owed).val.set at1.val item := by
      rw [hv, hp1v]; simp [Slice.set, Slice.setAtNat]
    refine ⟨{ s with owed := back p1, owed_len := len1 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hv, hplen], (fun h => by cases h), fun _ => ?_⟩
    refine ⟨by simpa using hlen1v, ?_, item, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    · intro k hk
      have hne : (s.owed_start.val + k) % ((owedLaw laws).view s.owed).length ≠ at1.val := by
        rw [hat1m]; exact mod_add_ne hstart hk hlen
      simp only [hvp, List.getElem?_set_ne (Ne.symm hne)]
    · rw [← hat1m, hvp, List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)]
  | ResetAck ak =>
    dsimp only
    obtain ⟨at0, hat0, hat0v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_start) (y := s.owed_len)
      (by rw [usize_max_eq]; omega))
    have hmod : ∃ at1, (if at0 >= Slice.len ((owedLaw laws).view s.owed) then
          at0 - Slice.len ((owedLaw laws).view s.owed) else ok at0) = ok at1 ∧
        at1.val = (s.owed_start.val + s.owed_len.val) % ((owedLaw laws).view s.owed).length ∧
        at1.val < ((owedLaw laws).view s.owed).length := by
      by_cases hge : at0 >= Slice.len ((owedLaw laws).view s.owed)
      · simp only [hge, ↓reduceIte]
        have hge' : ((owedLaw laws).view s.owed).length ≤ at0.val := by
          have : (Slice.len ((owedLaw laws).view s.owed)).val ≤ at0.val := hge
          omega
        obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.sub_spec (x := at0)
          (y := Slice.len ((owedLaw laws).view s.owed)) (by omega))
        refine ⟨at1, hat1, ?_, ?_⟩
        · have hat1_eq : at1.val = at0.val - ((owedLaw laws).view s.owed).length := by
            rw [hat1v.1, hcap_len]
          rw [hat1_eq, hat0v, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        · have hat1_eq : at1.val = at0.val - ((owedLaw laws).view s.owed).length := by
            rw [hat1v.1, hcap_len]
          omega
      · simp only [hge, ↓reduceIte]
        have hlt' : at0.val < ((owedLaw laws).view s.owed).length := by
          have : ¬ (Slice.len ((owedLaw laws).view s.owed)).val ≤ at0.val := hge
          omega
        exact ⟨at0, rfl, by rw [hat0v, Nat.mod_eq_of_lt (by omega)], hlt'⟩
    obtain ⟨at1, hat1, hat1m, hat1_lt⟩ := hmod
    let item : Owed :=
      { ends := ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK, tos := tos, hop_limit := hop,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
    obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
      (by rw [usize_max_eq]; simp; omega))
    simp only [lift, bind_ok]
    rw [hat0, bind_ok, hat1, bind_ok, hp1, bind_ok, hlen1, bind_ok]
    have hplen : p1.length = ((owedLaw laws).view s.owed).length := by simp [Slice.length, hp1v]
    have hv : (owedLaw laws).view (back p1) = p1 := hback p1 hplen
    have hvp : ((owedLaw laws).view (back p1)).val = ((owedLaw laws).view s.owed).val.set at1.val item := by
      rw [hv, hp1v]; simp [Slice.set, Slice.setAtNat]
    refine ⟨{ s with owed := back p1, owed_len := len1 }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hv, hplen], (fun h => by cases h), fun _ => ?_⟩
    refine ⟨by simpa using hlen1v, ?_, item, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    · intro k hk
      have hne : (s.owed_start.val + k) % ((owedLaw laws).view s.owed).length ≠ at1.val := by
        rw [hat1m]; exact mod_add_ne hstart hk hlen
      simp only [hvp, List.getElem?_set_ne (Ne.symm hne)]
    · rw [← hat1m, hvp, List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)]

theorem host_status_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName) :
    ∃ ans, Tcp.host_status mem s nm = ok ans ∧
      ((∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
          row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed ∧
          ∃ st, tcp_state_of row.incarnation.state = ok (some st) ∧ ans = .Status st) ∨
       ((mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none ∨
          ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
            (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed)) ∧
        ans = .Refused .ConnectionDoesNotExist)) := by
  unfold Tcp.host_status
  obtain ⟨o, _, ho, -⟩ := hRows.1 s.rows nm.row
  cases o with
  | none =>
    exact ⟨.Refused .ConnectionDoesNotExist, by rw [ho, bind_ok], Or.inr ⟨Or.inl ho, rfl⟩⟩
  | some row =>
    by_cases hne : (row.generation != nm.generation) = true
    · have hne' : row.generation ≠ nm.generation := by simpa [bne_iff_ne] using hne
      exact ⟨.Refused .ConnectionDoesNotExist, by rw [ho, bind_ok]; simp [hne],
        Or.inr ⟨Or.inr ⟨row, ho, Or.inl hne'⟩, rfl⟩⟩
    · have heq : row.generation = nm.generation :=
        UScalar.eq_of_val_eq (by simpa [bne_iff_ne] using hne)
      cases hst : row.incarnation.state with
      | Closed =>
        exact ⟨.Refused .ConnectionDoesNotExist, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inr ⟨Or.inr ⟨row, ho, Or.inr hst⟩, rfl⟩⟩
      | Listen =>
        exact ⟨.Status .Listen, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .Listen, by simp [tcp_state_of, hst], rfl⟩⟩
      | SynSent =>
        exact ⟨.Status .SynSent, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .SynSent, by simp [tcp_state_of, hst], rfl⟩⟩
      | SynReceived =>
        exact ⟨.Status .SynReceived, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .SynReceived, by simp [tcp_state_of, hst], rfl⟩⟩
      | Established =>
        exact ⟨.Status .Established, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .Established, by simp [tcp_state_of, hst], rfl⟩⟩
      | FinWait1 =>
        exact ⟨.Status .FinWait1, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .FinWait1, by simp [tcp_state_of, hst], rfl⟩⟩
      | FinWait2 =>
        exact ⟨.Status .FinWait2, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .FinWait2, by simp [tcp_state_of, hst], rfl⟩⟩
      | CloseWait =>
        exact ⟨.Status .CloseWait, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .CloseWait, by simp [tcp_state_of, hst], rfl⟩⟩
      | Closing =>
        exact ⟨.Status .Closing, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .Closing, by simp [tcp_state_of, hst], rfl⟩⟩
      | LastAck =>
        exact ⟨.Status .LastAck, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .LastAck, by simp [tcp_state_of, hst], rfl⟩⟩
      | TimeWait =>
        exact ⟨.Status .TimeWait, by rw [ho, bind_ok]; simp [hne, tcp_state_of, hst],
          Or.inl ⟨row, ho, heq, by simp [hst], .TimeWait, by simp [tcp_state_of, hst], rfl⟩⟩

/-! ## Reusable no-op `CallsEv` steppers (`unmatchedPath`, `unmatchedIcmp`, `hostRefused`, `localSetting`) -/

theorem nonDecreasing_snoc_ev {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hnd : NonDecreasing l) (ht : ev.time = some t)
    (hle : (tcpHostForm receiveBytes key).latest l ≤ t) :
    NonDecreasing (l ++ [ev]) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
  rw [List.mem_singleton] at hb; subst hb
  rw [ht] at htb; cases htb
  exact Nat.le_trans
    (latest_ge_of_mem (cfgOf := tcpLocalConfigOf receiveBytes) (secret := key)
      (tolPpm := 0) (cfg := tcpEndpointConfig) ha hta) hle

theorem latest_append_snoc {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) :
    (tcpHostForm receiveBytes key).latest l ≤ (tcpHostForm receiveBytes key).latest (l ++ [ev]) := by
  induction l with
  | nil => simp [Rfc.latest, tcpHostForm, HostCalls.form]
  | cons x xs ih =>
    simp only [List.cons_append, Rfc.latest, tcpHostForm, HostCalls.form] at ih ⊢
    omega

theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

theorem ackDeferredBelow_mono {M : Type} {l₁ l₂ : List (CallsEv M)} {nm : Nat} {rx : Rx}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂) (h : AckDeferredBelow l₁ nm rx) :
    AckDeferredBelow l₂ nm rx := by
  obtain ⟨t_def, hmem, h1, h2⟩ := h
  exact ⟨t_def, hsub _ hmem, h1, h2⟩

theorem ackDeadlinesOkCalls_mono {M : Type} {l₁ l₂ : List (CallsEv M)} {nm : Nat} {a : Agreed}
    {tr : List Event} (hsub : ∀ e, e ∈ l₁ → e ∈ l₂) (h : AckDeadlinesOkCalls l₁ nm a tr) :
    AckDeadlinesOkCalls l₂ nm a tr := by
  intro i j r hij hi hna hge
  rcases h i j r hij hi hna hge with ok | hdef
  · exact Or.inl ok
  · exact Or.inr (ackDeferredBelow_mono hsub hdef)

theorem finishedAckOkCalls_mono {M : Type} {l₁ l₂ : List (CallsEv M)} {nm : Nat} {a : Agreed}
    {tr : List Event} (hsub : ∀ e, e ∈ l₁ → e ∈ l₂) (h : FinishedAckOkCalls l₁ nm a tr) :
    FinishedAckOkCalls l₂ nm a tr := by
  intro i r hi hna
  rcases h i r hi hna with ⟨k, tx, hik, hk, ht, hacks⟩ | ⟨k, e, hik, hk, ht, hend⟩
  · exact Or.inl ⟨k, tx, hik, hk, ht.elim Or.inl (fun d => Or.inr (ackDeferredBelow_mono hsub d)), hacks⟩
  · exact Or.inr ⟨k, e, hik, hk, ht.elim Or.inl (fun d => Or.inr (ackDeferredBelow_mono hsub d)), hend⟩

theorem incFinishedCalls_mono {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {l₁ l₂ : List (CallsEv M)} {nm : Nat} {c : Inc M}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂) (h : IncFinishedCalls cfgOf secret tolPpm cfg l₁ nm c) :
    IncFinishedCalls cfgOf secret tolPpm cfg l₂ nm c := by
  obtain ⟨net, hnet, hunt, hack, howed, hpab, hfinAck, htw, hnop, hcl, hab, hret, hact⟩ := h
  exact ⟨net, hnet, hunt, ackDeadlinesOkCalls_mono hsub hack, howed, hpab,
    finishedAckOkCalls_mono hsub hfinAck, htw, hnop, hcl, hab, hret, hact⟩

theorem incLive_mono {M : Type} {P Q : Inc M → Prop} (himp : ∀ c, P c → Q c)
    (cs : List (Inc M)) (h : IncLive P cs) : IncLive Q cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih => exact ⟨fun hns => himp c (h.1 hns), ih h.2⟩

theorem rowMatchesInc_of_toHostLog_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (heq : toHostLog l' = toHostLog l)
    (h : RowMatchesInc lwB lwE l nm row inc) :
    RowMatchesInc lwB lwE l' nm row inc :=
  { h with
    in_names := by rw [heq]; exact h.in_names
    listen_sync := fun hs => by rw [heq]; exact h.listen_sync hs
    syn_recv_listen_carried := fun h1 h2 h3 => by
      rw [heq]; exact h.syn_recv_listen_carried h1 h2 h3 }

/-- Check unmatched ICMP events in a prefix and in its appended suffix. -/
theorem unmatchedIcmpOk_append_iff {pre post : List (CallsEv Msg)}
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} :
    UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (pre ++ post) ↔
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig pre ∧
      ∀ i t e, post[i]? = some (.unmatchedIcmp t e) → e.protocol = 6 →
        ∀ pair, icmpQuotedPair e = some pair →
          ∀ cs, HostReads (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig
            (toHostLog (pre ++ post.take i)) cs →
            pair ∉ (held cs (toHostLog (pre ++ post.take i))).tcbs := by
  constructor
  · intro all
    refine ⟨?_, ?_⟩
    · intro i t e event protocol pair quote cs reads
      have before := (List.getElem?_eq_some_iff.mp event).1
      have actual : (pre ++ post)[i]? = some (.unmatchedIcmp t e) := by
        rwa [List.getElem?_append_left before]
      have beforeEvent : (pre ++ post).take i = pre.take i :=
        List.take_append_of_le_length (Nat.le_of_lt before)
      have unmatched := all i t e actual protocol pair quote cs (by rwa [beforeEvent])
      rwa [beforeEvent] at unmatched
    · intro i t e event protocol pair quote cs reads
      have actual : (pre ++ post)[pre.length + i]? = some (.unmatchedIcmp t e) := by
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        exact event
      have beforeEvent : (pre ++ post).take (pre.length + i) = pre ++ post.take i := by
        rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
      have unmatched := all (pre.length + i) t e actual protocol pair quote cs (by rwa [beforeEvent])
      rwa [beforeEvent] at unmatched
  · rintro ⟨before, after⟩ i t e event protocol pair quote cs reads
    by_cases early : i < pre.length
    · rw [List.getElem?_append_left early] at event
      rw [List.take_append_of_le_length (Nat.le_of_lt early)] at reads ⊢
      exact before i t e event protocol pair quote cs reads
    · rw [List.getElem?_append_right (by omega)] at event
      have beforeEvent : (pre ++ post).take i = pre ++ post.take (i - pre.length) := by
        rw [List.take_append, List.take_of_length_le (by omega)]
      rw [beforeEvent] at reads ⊢
      exact after _ t e event protocol pair quote cs reads

/-- Inserting a call event that contributes no host event preserves the
quoted-pair checks for older and later ICMP events. -/
theorem unmatchedIcmpOk_insert_empty_host {pre post : List (CallsEv Msg)}
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} (ev : CallsEv Msg)
    (empty : toHostLog [ev] = []) :
    UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig
        ((pre ++ [ev]) ++ post) ↔
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (pre ++ post) ∧
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes) key 0 tcpEndpointConfig (pre ++ [ev]) := by
  have same (i : Nat) :
      toHostLog ((pre ++ [ev]) ++ post.take i) = toHostLog (pre ++ post.take i) := by
    simp only [toHostLog_append, empty, List.append_nil]
  rw [unmatchedIcmpOk_append_iff, unmatchedIcmpOk_append_iff (pre := pre) (post := post)]
  simp only [same]
  constructor
  · rintro ⟨beforeEvent, later⟩
    exact ⟨⟨(unmatchedIcmpOk_append_iff.mp beforeEvent).1, later⟩, beforeEvent⟩
  · rintro ⟨⟨_, later⟩, beforeEvent⟩
    exact ⟨beforeEvent, later⟩

/-- Step `Kept`, `TcpTopRel`, `At`, and `OnTime` across any single event `ev`
timed at `r.clock l now` that leaves `toHostLog`, `owedState`, and `pendingReports`
unchanged. The appended ICMP demultiplexing condition is explicit,
while advancing `s.clock` to `eff` (`eff.val = max s.clock.val now.val`). -/
theorem step_noop_event_with {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (htime : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hthl : toHostLog [ev] = [])
    (howed : ∀ st, HostCalls.owedStep st ev = some st)
    (hrep : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ [ev]))
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down)
    {cs : Nat → List (Inc Msg)}
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l) (hdue : DueInv mem laws s cs l) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs ∧
    RowsInv mem laws config key { s with clock := eff } cs (l ++ [ev]) ∧
    NotBeforeInv mem laws { s with clock := eff } cs (l ++ [ev]) ∧
    DueInv mem laws { s with clock := eff } cs (l ++ [ev]) := by
  let r := tcpHostForm config.receive_bytes key
  let t := r.clock l now
  have ht_ge : r.latest l ≤ t := Nat.le_max_right _ _
  have hclk_le : s.clock.val ≤ eff.val := by rw [heff]; exact Nat.le_max_left _ _
  have htohl_eq : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append, hthl, List.append_nil]
  have howed_eq : owedState (l ++ [ev]) = owedState l := by
    unfold owedState
    rw [owedFrom_append]
    cases hoq : owedFrom OwedState.empty l with
    | none => rfl
    | some st => simp [owedFrom, howed st]
  have hrep_eq : pendingReports (l ++ [ev]) = pendingReports l := by
    unfold pendingReports
    rw [pendingReportsFrom_append]
    cases hpr : pendingReportsFrom [] l with
    | none => rfl
    | some prs => simp [pendingReportsFrom, hrep prs]
  have hnd' : NonDecreasing (l ++ [ev]) :=
    nonDecreasing_snoc_ev hRel.clock_inv.non_decreasing htime ht_ge
  have hlat_eq : r.latest (l ++ [ev]) = t := by
    have hlat_app : ∀ (a b : List (CallsEv Msg)), r.latest (a ++ b) = max (r.latest a) (r.latest b) := by
      intro a b
      induction a with
      | nil => simp [Rfc.latest]
      | cons x rest ih =>
        simp only [List.cons_append, Rfc.latest, ih, Nat.max_assoc]
    rw [hlat_app]
    have hsing : r.latest [ev] = t := by
      have ht_ev : r.time ev = some t := htime
      simp only [Rfc.latest, ht_ev, Option.getD_some, Nat.max_zero]
    rw [hsing, Nat.max_eq_right ht_ge]
  have hclk_eq : eff.val = r.latest (l ++ [ev]) := by
    rw [hlat_eq, heff, hRel.clock_inv.clock_eq]
    show max (r.latest l) now.val = max now.val (r.latest l)
    exact Nat.max_comm _ _
  have hrec_back : r.Recoverable (l ++ [ev]) (r.latest (l ++ [ev])) → r.Recoverable l (r.latest l) := by
    rintro ⟨tail, hown, hfrom, ⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩
    have hth_eq : toHostLog ((l ++ [ev]) ++ tail) = toHostLog (l ++ tail) := by
      rw [toHostLog_append, htohl_eq, toHostLog_append]
    have hdef_back : ∀ nm rx, AckDeferredBelow ((l ++ [ev]) ++ tail) nm rx → AckDeferredBelow (l ++ tail) nm rx := by
      rintro nm rx ⟨td, hmem, h1, h2⟩
      rw [List.mem_append, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (hl | heq) | ht
      · exact ⟨td, List.mem_append_left _ hl, h1, h2⟩
      · exact absurd heq.symm (hne_def td nm)
      · exact ⟨td, List.mem_append_right _ ht, h1, h2⟩
    refine ⟨tail, hown, fun e he ta hta => Nat.le_trans (by rw [hlat_eq]; exact ht_ge) (hfrom e he ta hta),
      ⟨cs_t, by rwa [← hth_eq], ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro nm hnm c hc i j rx hij hi hna hj
      rcases hack_t nm (by rwa [hth_eq]) c hc i j rx hij hi hna hj with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (hdef_back nm rx h2)
    · intro nm hnm
      refine incLive_mono (fun c hc => ?_) _ (hfin_t nm (by rwa [hth_eq]))
      obtain ⟨net, hnet, het, hack, how, hpa, hfa, htw, hnp, hcl, hab, hre, hao⟩ := hc
      refine ⟨net, hnet, het, fun i j rx hij hi hna hj => ?_, how, hpa, fun i rx hi hna => ?_, htw, hnp, hcl, hab, hre, hao⟩
      · rcases hack i j rx hij hi hna hj with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (hdef_back nm rx h2)
      · rcases hfa i rx hi hna with ⟨k, tx, hik, hk, hcond, hacks⟩ | ⟨k, e, hik, hk, hcond, hend⟩
        · exact Or.inl ⟨k, tx, hik, hk, hcond.imp id (hdef_back nm rx), hacks⟩
        · exact Or.inr ⟨k, e, hik, hk, hcond.imp id (hdef_back nm rx), hend⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append] at hf2
      rw [owedFrom_append]
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some, List.singleton_append, owedFrom, howed st] at hf2
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append] at hf3
      rw [pendingReportsFrom_append]
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some, List.singleton_append, pendingReportsFrom, hrep prs] at hf3
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (unmatchedIcmpOk_insert_empty_host ev hthl).mp unmatched |>.1, ?_⟩
      · unfold NonDecreasing at times ⊢
        rw [List.pairwise_append] at times
        rw [List.pairwise_append]
        exact ⟨hRel.clock_inv.non_decreasing, times.2.1,
          fun a ha b hb ta tb hta htb => times.2.2 a (List.mem_append_left _ ha) b hb ta tb hta htb⟩
      · simpa only [HostChallengeThrottleOk, hth_eq] using throttle
  have hall' : r.Allowed (l ++ [ev]) := by
    obtain ⟨ha1, ha2, ha3, _, _, throttle⟩ := hRel.kept.allowed
    refine ⟨?_, ?_, ?_, hnd', icmp, ?_⟩
    · rwa [htohl_eq]
    · rwa [howed_eq]
    · rwa [hrep_eq]
    · simpa only [HostChallengeThrottleOk, htohl_eq] using throttle
  have hkept' : Kept r tcpReading (l ++ [ev]) (h ++ xs) := by
    have kb : l.flatMap CallsEv.below = tookBelow tcpReading [] h := hRel.kept.below
    have ka : l.flatMap CallsEv.above = tookAbove tcpReading [] h := hRel.kept.above
    refine ⟨hall', ?_, ?_, ?_, ?_⟩
    · show (l ++ [ev]).flatMap CallsEv.below = tookBelow tcpReading [] (h ++ xs)
      rw [List.flatMap_append, kb, tookBelow_append, List.nil_append]
      simpa using hbelow
    · show (l ++ [ev]).flatMap CallsEv.above = tookAbove tcpReading [] (h ++ xs)
      rw [List.flatMap_append, ka, tookAbove_append, List.nil_append]
      simpa using habove
    · show List.Forall₂ tcpReading.up (ups (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.up)
      rw [ups_append, List.flatMap_append]
      exact forall₂_append hRel.kept.up (by simpa using hup)
    · show List.Forall₂ tcpReading.down (downs (h ++ xs)) ((l ++ [ev]).flatMap CallsEv.down)
      rw [downs_append, List.flatMap_append]
      exact forall₂_append hRel.kept.down (by simpa using hdown)
  let s' : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) :=
    { key_eq := hRel.clock_inv.key_eq
      non_decreasing := hnd'
      clock_eq := hclk_eq
      host_time_le := fun e he ta hta =>
        Nat.le_trans (hRel.clock_inv.host_time_le e (by rwa [htohl_eq] at he) ta hta) hclk_le
      owed_cap_pos := hRel.clock_inv.owed_cap_pos
      owed_cap_ok := hRel.clock_inv.owed_cap_ok
      owed_len_le := hRel.clock_inv.owed_len_le
      owed_start_lt := hRel.clock_inv.owed_start_lt
      turn_bound := hRel.clock_inv.turn_bound
      deferred_clock := fun hne => Nat.le_trans (hRel.clock_inv.deferred_clock hne) hclk_le
      row_now_le := fun i row hslot => Nat.le_trans (hRel.clock_inv.row_now_le i row hslot) hclk_le
      row_ecn_hold_clock := fun i row hslot =>
        (hRel.clock_inv.row_ecn_hold_clock i row hslot).clock_mono hclk_le
      row_fresh_isn := fun i row hslot =>
        (hRel.clock_inv.row_fresh_isn i row hslot).clock_mono hclk_le }
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) :=
    { owed_match := by rw [howed_eq]; exact hRel.host_queue.owed_match
      deferred_rows_sync := hRel.host_queue.deferred_rows_sync
      deferred_row_logged := fun i row hslot hne hcm =>
        List.mem_append_left _ (hRel.host_queue.deferred_row_logged i row hslot hne hcm)
      deferred_tw_live := fun i row hslot hne hcm =>
        (hRel.host_queue.deferred_tw_live i row hslot hne hcm)
      deferred_owed_imp := hRel.host_queue.deferred_owed_imp
      deferred_mask_bits := hRel.host_queue.deferred_mask_bits
      deferred_at_far := hRel.host_queue.deferred_at_far
      reports_owed_sound := hRel.host_queue.reports_owed_sound
      advice_owed_sound := hRel.host_queue.advice_owed_sound
      pending_reports_match := by rw [hrep_eq]; exact hRel.host_queue.pending_reports_match }
  have hwit' :
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs ∧
      RowsInv mem laws config key s' cs (l ++ [ev]) ∧
      NotBeforeInv mem laws s' cs (l ++ [ev]) ∧
      DueInv mem laws s' cs (l ++ [ev]) := by
    have hact_mp : ∀ i row inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row inc →
        ActiveRowInc mem laws s cs l i row inc := by
      rintro i row inc ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, rowMatchesInc_of_toHostLog_eq htohl_eq.symm h4⟩
    have hown_mpr : ∀ nm inc, ActiveRowOwns mem laws s l nm inc →
        ActiveRowOwns mem laws s' (l ++ [ev]) nm inc := by
      rintro nm inc ⟨i, row, h1, h2, h3, h4⟩
      exact ⟨i, row, h1, h2, h3, rowMatchesInc_of_toHostLog_eq htohl_eq h4⟩
    refine ⟨by rwa [htohl_eq], ?_, ?_, ?_⟩
    · exact
        { count_ok := hrows.count_ok
          gen_mono := fun i row g hslot hmem => hrows.gen_mono i row g hslot (by rwa [htohl_eq] at hmem)
          cold_mask_sound := hrows.cold_mask_sound
          live_no_reset := hrows.live_no_reset
          live_no_close_report := hrows.live_no_close_report
          est_fin_none := hrows.est_fin_none
          est_recv_fin := hrows.est_recv_fin
          rx_shift_eq := hrows.rx_shift_eq
          retrans_limits_wf := hrows.retrans_limits_wf
          syn_una_iss_sync := hrows.syn_una_iss_sync
          ts_offset_sync := hrows.ts_offset_sync
          receive_shift_sync := hrows.receive_shift_sync
          pre_sync_clean := hrows.pre_sync_clean
          send_max_le_buf := hrows.send_max_le_buf
          reopen_no_syn_data := fun nm hnm => hrows.reopen_no_syn_data nm (by rwa [htohl_eq] at hnm)
          listen_start_clean := fun nm hnm => hrows.listen_start_clean nm (by rwa [htohl_eq] at hnm)
          all_syns_ws := fun nm hnm => hrows.all_syns_ws nm (by rwa [htohl_eq] at hnm)
          slot_wf := fun i row hslot => by
            have hwf := hrows.slot_wf i row hslot
            refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
              hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
            · intro hlis
              obtain ⟨hwk, inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hlis
              exact ⟨hwk, inc, hlast, rowMatchesInc_of_toHostLog_eq htohl_eq hrm, hpos⟩
            · intro hft
              obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, hrm, hpos⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
              exact ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15,
                f16, f17, f18, f19, f20, f21, f22, f23, f24, f25, f26, f27, f28, f29,
                inc, hlast, rowMatchesInc_of_toHostLog_eq htohl_eq hrm, hpos⟩
          closed_inc_ended := fun nm hnm inc hinc hna => by
            obtain ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩, hack⟩ :=
              hrows.closed_inc_ended nm (by rwa [htohl_eq] at hnm) inc hinc (fun h => hna (hown_mpr nm inc h))
            exact ⟨hend, ⟨net, hnet, het, how, hpa, htw, hnp, hcl, hab, hre, hao⟩,
              fun hrec =>
                let ⟨h1, h2⟩ := hack (hrec_back hrec)
                ⟨ackDeadlinesOkCalls_mono (fun e he => List.mem_append_left _ he) h1,
                 finishedAckOkCalls_mono (fun e he => List.mem_append_left _ he) h2⟩⟩
          unique_tcb := hrows.unique_tcb
          unique_listen := hrows.unique_listen
          reopen_saved_sync := fun i row inc ha => hrows.reopen_saved_sync i row inc (hact_mp i row inc ha) }
    · exact
        { rto_floor := fun i row inc ha => hnb.rto_floor i row inc (hact_mp i row inc ha)
          persist_floor := fun i row inc ha => hnb.persist_floor i row inc (hact_mp i row inc ha)
          persist_at_una := fun i row inc ha =>
            (hnb.persist_at_una i row inc (hact_mp i row inc ha)).clock_mono hclk_le
          time_wait_exact := fun i row inc ha => hnb.time_wait_exact i row inc (hact_mp i row inc ha)
          time_wait_only := hnb.time_wait_only
          user_timeout_valid := hnb.user_timeout_valid
          idle_positive_and_eligible := hnb.idle_positive_and_eligible
          idle_deadlines_exact := hnb.idle_deadlines_exact
          rtt_min_floor := hnb.rtt_min_floor
          timers_wake_eq := hnb.timers_wake_eq }
    · exact
        { owed_conn_replies := fun i row inc ha => hdue.owed_conn_replies i row inc (hact_mp i row inc ha)
          active_open_syn_due := fun i row inc ha hss hnx =>
            (hdue.active_open_syn_due i row inc (hact_mp i row inc ha) hss hnx).imp id (fun h2 => ⟨h2.1, h2.2.imp id (fun h3 => by dsimp only [s']; omega)⟩)
          ack_deadline_armed := fun i row inc idx rx ha hidx hna hno => by
            obtain ⟨h1, h2, h3, hdisj⟩ := hdue.ack_deadline_armed i row inc idx rx (hact_mp i row inc ha) hidx hna hno
            refine ⟨h1, h2, h3, ?_⟩
            rcases hdisj with ha1 | ⟨ha2a, ha2b, hdef⟩ | ha3
            · exact Or.inl ha1
            · exact Or.inr (Or.inl ⟨ha2a, ha2b, hdef.elim
                (fun d => Or.inl (ackDeferredBelow_mono (fun e he => List.mem_append_left _ he) d))
                (fun hle => Or.inr (Nat.le_trans hle hclk_le))⟩)
            · exact Or.inr (Or.inr ha3)
          unacked_rto_armed := fun i row inc t0 ha heo => by
            obtain ⟨hlt, hdisj⟩ := hdue.unacked_rto_armed i row inc t0 (hact_mp i row inc ha) heo
            refine ⟨hlt, ?_⟩
            rcases hdisj with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (h3.of_frame (le_refl _) id hclk_le))
          unacked_retransmit_armed := fun i row inc ha hlt => by
            rcases hdue.unacked_retransmit_armed i row inc (hact_mp i row inc ha) hlt with h1 | h2 | h3
            · exact Or.inl h1
            · exact Or.inr (Or.inl (h2.of_frame (le_refl _) id hclk_le))
            · exact Or.inr (Or.inr h3)
          zwp_armed := fun i row inc b ha hpw hlen => by
            obtain ⟨h1, h2⟩ := hdue.zwp_armed i row inc b (hact_mp i row inc ha) hpw hlen
            refine ⟨fun heq => ?_, fun hlt => ?_⟩
            · rcases h1 heq with a1 | a2 | hrt_zwp | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (Or.inl hrt_zwp))
              · exact Or.inr (Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le)))
            · rcases h2 hlt with a1 | a2 | a3
              · exact Or.inl a1
              · exact Or.inr (Or.inl a2)
              · exact Or.inr (Or.inr (a3.of_frame (le_refl _) id hclk_le))
          fin_queued_ready := fun i row inc ha => hdue.fin_queued_ready i row inc (hact_mp i row inc ha)
          fin_queued_progress := fun i row inc ha hfq =>
            (hdue.fin_queued_progress i row inc (hact_mp i row inc ha) hfq).imp id
              (fun h1 => h1.imp id (fun h2 => h2.imp id (fun hle => by dsimp only [s']; omega)))
          unsent_progress := fun i row inc ha hft hns hlen heq =>
            (hdue.unsent_progress i row inc (hact_mp i row inc ha) hft hns hlen heq).imp id
              (fun h1 => h1.imp id (fun hle => by dsimp only [s']; omega))
          pending_reset_tracked := hdue.pending_reset_tracked
          pending_report_pullable := fun i row inc ha => hdue.pending_report_pullable i row inc (hact_mp i row inc ha) }
  refine ⟨⟨hkept', hclock', hqueue', ⟨cs, hwit'⟩, htohl_eq.symm ▸ hRel.no_wire_close, htohl_eq.symm ▸ hRel.no_rtt_cleared,
    htohl_eq.symm ▸ hRel.open_first⟩, ?_, ?_, hwit'⟩
  · intro e he t' ht'
    rw [List.mem_singleton] at he; subst he
    change e.time = some t' at ht'
    rw [htime] at ht'; exact (Option.some.inj ht').symm
  · intro ⟨tail, hown, hfrom, hfin⟩
    refine ⟨tail, hown, hfrom, ?_⟩
    obtain ⟨⟨cs_t, hreads_t, hack_t, hfin_t⟩, hf2, hf3, hf4⟩ := hfin
    have hsub : ∀ e, e ∈ l ++ tail → e ∈ (l ++ [ev]) ++ tail := fun e he => by
      rcases List.mem_append.mp he with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ h2
    have hth_eq : toHostLog ((l ++ [ev]) ++ tail) = toHostLog (l ++ tail) := by
      rw [toHostLog_append, htohl_eq, toHostLog_append]
    refine ⟨⟨cs_t, by rwa [hth_eq], fun nm hnm c hc =>
        ackDeadlinesOkCalls_mono hsub (hack_t nm (by rwa [hth_eq] at hnm) c hc),
      fun nm hnm => incLive_mono (fun c => incFinishedCalls_mono hsub) _
        (hfin_t nm (by rwa [hth_eq] at hnm))⟩, ?_, ?_, ?_⟩
    · unfold owedState at hf2 ⊢
      rw [List.append_assoc, owedFrom_append]
      rw [owedFrom_append] at hf2
      cases hoq : owedFrom OwedState.empty l with
      | none => rw [hoq] at hf2; cases hf2
      | some st =>
        rw [hoq] at hf2
        simp only [Option.bind_some] at hf2 ⊢
        rw [List.singleton_append, owedFrom, howed st]
        exact hf2
    · unfold pendingReports at hf3 ⊢
      rw [List.append_assoc, pendingReportsFrom_append]
      rw [pendingReportsFrom_append] at hf3
      cases hpr : pendingReportsFrom [] l with
      | none => rw [hpr] at hf3; cases hf3
      | some prs =>
        rw [hpr] at hf3
        simp only [Option.bind_some] at hf3 ⊢
        rw [List.singleton_append, pendingReportsFrom, hrep prs]
        exact hf3
    · obtain ⟨times, unmatched, throttle⟩ := hf4
      refine ⟨?_, (unmatchedIcmpOk_insert_empty_host ev hthl).mpr ⟨unmatched, icmp⟩, ?_⟩
      · unfold NonDecreasing at times ⊢
        rw [List.pairwise_append] at times
        rw [List.pairwise_append]
        refine ⟨hnd', times.2.1, fun a ha b hb ta tb hta htb => ?_⟩
        rcases List.mem_append.mp ha with ha' | ha'
        · exact times.2.2 a ha' b hb ta tb hta htb
        · rw [List.mem_singleton] at ha'; subst ha'
          rw [htime] at hta; cases hta
          exact hfrom b hb tb htb
      · simpa only [HostChallengeThrottleOk, hth_eq] using throttle


/-- `step_noop_event_with` at the relation's own witness. -/
theorem step_noop_event {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h xs : List LayerEv}
    (now eff : U64) (ev : CallsEv Msg)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (htime : ev.time = some ((tcpHostForm config.receive_bytes key).clock l now))
    (hthl : toHostLog [ev] = [])
    (howed : ∀ st, HostCalls.owedStep st ev = some st)
    (hrep : ∀ prs, HostCalls.reportsStep prs ev = some prs)
    (hne_def : ∀ td nm, ev ≠ .deferred td nm)
    (icmp : UnmatchedIcmpOk (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (l ++ [ev]))
    (hbelow : ev.below = tookBelow tcpReading h xs)
    (habove : ev.above = tookAbove tcpReading h xs)
    (hup : List.Forall₂ tcpReading.up (ups xs) ev.up)
    (hdown : List.Forall₂ tcpReading.down (downs xs) ev.down) :
    TcpTopRel mem laws config key { s with clock := eff } (l ++ [ev]) (h ++ xs) ∧
    (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) [ev] ∧
    OnTime (tcpHostForm config.receive_bytes key) l [ev]
      ((tcpHostForm config.receive_bytes key).clock l now)
      ((tcpHostForm config.receive_bytes key).clock l now) := by
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hRel.witness
  obtain ⟨rel, at_, on, -⟩ := step_noop_event_with now eff ev hRel heff htime hthl howed hrep
    hne_def icmp hbelow habove hup hdown hreads hrows hnb hdue
  exact ⟨rel, at_, on⟩

end TcpLayerTopHandshakeSpecs
