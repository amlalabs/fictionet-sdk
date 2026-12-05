import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## `Tcp.find_for` -/

variable {M Bf Rn Rw Ow : Type}

private theorem find_for_loop_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (count : Usize)
    (fuel : Nat) (listener at_ : Usize)
    (hfuel : count.val - at_.val ≤ fuel)
    (hlis_bound : listener = count ∨
      (listener.val < at_.val ∧ listener.val < count.val ∧
        ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t listener = ok (some r) ∧
          MatchesPeerListen r net dp))
    (hno_conn : ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      ¬ MatchesPeerConn r net sp dp)
    (hno_lis : listener = count → ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      ¬ MatchesPeerListen r net dp) :
    ∃ res, Tcp.find_for_loop mem t net sp dp count listener at_ = ok res ∧
      (∀ i, res = some i → i.val < count.val ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
          (MatchesPeerConn row net sp dp ∨
            (MatchesPeerListen row net dp ∧
              ∀ j : Usize, j.val < count.val → ∀ r',
                mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r') →
                ¬ MatchesPeerConn r' net sp dp))) ∧
      (res = none →
        ∀ j : Usize, j.val < count.val → ∀ r,
          mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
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

theorem find_for_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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

private theorem connection_loop_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (ends : conn.Ends) (count : Usize) (fuel : Nat) (at_ : Usize)
    (hfuel : count.val - at_.val ≤ fuel)
    (hprev : ∀ j : Usize, j.val < at_.val → ∀ r,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      ¬ (HasFourTuple r.state ∧ r.ends = ends)) :
    ∃ res, Tcp.connection_loop mem t ends count at_ = ok res ∧
      (∀ i, res = some i → i.val < count.val ∧
        ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t i = ok (some row) ∧
          HasFourTuple row.state ∧ row.ends = ends) ∧
      (res = none → ∀ j : Usize, j.val < count.val → ∀ r,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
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

theorem connection_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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

private theorem connect_conflicts_loop_spec
    {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (skip : Usize) (ends : conn.Ends) (count : Usize) (fuel : Nat) (i : Usize)
    (hfuel : count.val - i.val ≤ fuel)
    (hprev : ∀ j : Usize, j.val < i.val → j ≠ skip → ∀ r,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) →
      ¬ (HasFourTuple r.incarnation.state ∧ r.incarnation.ends = ends)) :
    ∃ b, Tcp.connect_conflicts_loop mem t skip ends count i = ok b ∧
      (b = true ↔ ∃ j : Usize, j.val < count.val ∧ j ≠ skip ∧
        ∃ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row t j = ok (some r) ∧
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

theorem connect_conflicts_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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

theorem listen_conflicts_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (count : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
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

theorem owe_with_ts_spec {mem : memory.Memory M Bf Rn Rw Ow}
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

end TcpLayerTopHandshakeSpecs
