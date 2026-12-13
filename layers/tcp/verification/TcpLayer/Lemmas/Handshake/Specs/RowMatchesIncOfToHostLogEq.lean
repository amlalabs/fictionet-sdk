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
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.ConnectionLoop
import TcpLayer.Effect.Tcp.ConnectConflicts
import TcpLayer.Effect.Tcp.ConnectConflictsLoop
import TcpLayer.Effect.Tcp.Connection

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## `Tcp.find_for` -/

variable {M Bf Rn Rw Ow : Type}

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
  obtain ⟨res, hres⟩ := TcpLayerFindFor.find_for_ok hRows s net sp dp hcnt
  have connects {r : conn.Conn Bf Rn} (h : matches_peer r net sp dp = ok .Connection) :
      MatchesPeerConn r net sp dp := by
    obtain ⟨m, hm, hc, -⟩ := matches_peer_spec r net sp dp
    rw [hm] at h; obtain rfl := ok_inj h; exact hc.mp rfl
  have listens {r : conn.Conn Bf Rn} (h : matches_peer r net sp dp = ok .Listener) :
      MatchesPeerListen r net dp := by
    obtain ⟨m, hm, -, hl⟩ := matches_peer_spec r net sp dp
    rw [hm] at h; obtain rfl := ok_inj h; exact hl.mp rfl
  have notConnection {j : Usize} {r : conn.Conn Bf Rn}
      (passed : TcpLayerFindFor.Answers mem s.rows net sp dp j .Listener ∨
        TcpLayerFindFor.Answers mem s.rows net sp dp j .No)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r)) :
      ¬ MatchesPeerConn r net sp dp := by
    obtain ⟨m, hm, hc, -⟩ := matches_peer_spec r net sp dp
    intro conn
    obtain rfl := hc.mpr conn
    rcases passed with answered | answered <;>
      cases Result.ok_injective (hm.symm.trans (TcpLayerFindFor.answers_row slot answered))
  have unmatched {j : Usize} {r : conn.Conn Bf Rn}
      (passed : TcpLayerFindFor.Answers mem s.rows net sp dp j .No)
      (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j = ok (some r)) :
      ¬ MatchesPeerConn r net sp dp ∧ ¬ MatchesPeerListen r net dp := by
    obtain ⟨m, hm, hc, hl⟩ := matches_peer_spec r net sp dp
    have no := TcpLayerFindFor.answers_row slot passed
    rw [hm] at no; obtain rfl := ok_inj no
    exact ⟨fun c => (by cases hc.mpr c), fun l => (by cases hl.mpr l)⟩
  refine ⟨res, hres, ?_, ?_⟩
  · intro i hi
    subst hi
    obtain ⟨_, readCount, picks⟩ := (TcpLayerFindFor.find_for_effect _ _ _ _ _).mp hres
    rw [hcnt] at readCount; obtain rfl := ok_inj readCount
    cases picks with
    | connection below answers _ =>
      rcases answers with ⟨-, ⟨⟩⟩ | ⟨_, slot, connected⟩
      exact ⟨_, ⟨_, hcnt, below, slot⟩, Or.inl (connects connected)⟩
    | @listener i below answers before after =>
      have listenerHere := answers
      rcases answers with ⟨-, ⟨⟩⟩ | ⟨_, slot, listened⟩
      refine ⟨_, ⟨_, hcnt, below, slot⟩, Or.inr ⟨listens listened, fun j r' ⟨n, hn, hj, hr'⟩ => ?_⟩⟩
      rw [hcnt] at hn; obtain rfl := ok_inj hn
      rcases Nat.lt_trichotomy j.val i.val with lt | same | gt
      · exact notConnection (Or.inr (before j lt)) hr'
      · obtain rfl : j = i := UScalar.eq_of_val_eq same
        exact notConnection (Or.inl listenerHere) hr'
      · exact notConnection (after j gt hj) hr'
  · intro hn j r ⟨n, hcn, hj, hr⟩
    subst hn
    obtain ⟨_, readCount, picks⟩ := (TcpLayerFindFor.find_for_effect _ _ _ _ _).mp hres
    cases picks with
    | none all =>
      rw [hcnt] at readCount hcn; obtain rfl := ok_inj readCount; obtain rfl := ok_inj hcn
      exact unmatched (all j hj) hr

private theorem connection_loop_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : Rw) (ends : conn.Ends) (count at_ : Usize)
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
  obtain ⟨readSlot, _, _, _⟩ := hRows
  obtain ⟨out, walk⟩ := Loop.LoopFirst.exists_of_step
    (n := count) (Skip := TcpEffect.ConnectionSkip mem t ends)
    (Hit := TcpEffect.ConnectionHit mem t ends) (dflt := none) (start := at_) (by
      intro i _ _
      obtain ⟨row, _, read, _⟩ := readSlot t i
      cases row with
      | none => exact Or.inl (.empty (read := read))
      | some row =>
        obtain ⟨kind, matched, _⟩ := matches_row_conn_spec row ends
        by_cases connection : kind = .Connection
        · subst kind
          exact Or.inr ⟨some i, .found (read := read) (matched := matched)⟩
        · exact Or.inl (.other (read := read) (matched := matched) (different := connection)))
  refine ⟨out, (TcpEffect.connection_loop_effect mem t ends count at_ out).mpr walk, ?_, ?_⟩
  · intro i equal
    subst out
    cases walk with
    | hit _ below _ found =>
      match found with
      | .found (row := row) (read := read) (matched := matched) =>
        obtain ⟨kind, same, iff⟩ := matches_row_conn_spec row ends
        rw [matched] at same
        obtain rfl := Library.ok_inj same
        exact ⟨below, row, read, iff.mp rfl⟩
  · intro equal j below row read
    subst out
    cases walk with
    | hit _ _ _ found => cases found
    | none all =>
      by_cases earlier : j.val < at_.val
      · exact hprev j earlier row read
      · match all j (Nat.le_of_not_gt earlier) below with
        | .empty (read := empty) =>
          rw [read] at empty
          cases Library.ok_inj empty
        | .other (read := otherRead) (matched := matched) (different := different) =>
          rw [read] at otherRead
          obtain rfl := Option.some.inj (Library.ok_inj otherRead)
          obtain ⟨kind, same, iff⟩ := matches_row_conn_spec row ends
          rw [matched] at same
          obtain rfl := Library.ok_inj same
          exact fun connection => different (iff.mpr connection)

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
  simp only [TcpEffect.Tcp.connection_eq]
  rw [hcnt, bind_ok]
  obtain ⟨res, hres, hsome, hnone⟩ := connection_loop_spec hRows s.rows ends count 0#usize (fun _ hj => by simp at hj)
  refine ⟨res, hres, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi_lt, row, hrow, hft, heq⟩ := hsome i hi
    exact ⟨row, ⟨count, hcnt, hi_lt, hrow⟩, hft, heq⟩
  · intro hn j r ⟨n, hcn, hj_lt, hr⟩
    rw [hcnt] at hcn; obtain rfl := ok_inj hcn
    exact hnone hn j hj_lt r hr

/-! ## `Tcp.connect_conflicts` -/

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
    rw [TcpEffect.Tcp.connect_conflicts_loop_eq]
    have hge : ¬ (i < count) := fun h => by have : i.val < count.val := h; omega
    simp only [hge, ↓reduceIte]
    have hi_ge : count.val ≤ i.val := by have : ¬ (i.val < count.val) := hge; omega
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hne r hr hc1 hc2; exact hprev j (by omega) hne r hr ⟨hc1, hc2⟩
  | succ fuel ih =>
    rw [TcpEffect.Tcp.connect_conflicts_loop_eq]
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
  simp only [TcpEffect.Tcp.connect_conflicts_eq]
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

theorem owe_with_ts_spec_full {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (quiet : reply ≠ .Advise := by nofun) :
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
          item.syn_mss = 0#u16 ∧
          (match reply with
           | .None => False
           | .Advise => False
           | .Reset sq => item.seq = sq ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
           | .ResetAck ak => item.seq = 0#u32 ∧ item.ack = ak ∧ item.flags = (arrive.RST ||| arrive.ACK))) := by
  obtain ⟨back, hmut, hback⟩ := (owedLaw laws).as_mut s.owed
  have hroom : s.owed_len < Slice.len ((owedLaw laws).view s.owed) := by
    have : s.owed_len.val < (Slice.len ((owedLaw laws).view s.owed)).val := by
      rw [Slice.len_val]; exact hlen
    exact this
  have hcap_len : (Slice.len ((owedLaw laws).view s.owed)).val = ((owedLaw laws).view s.owed).length :=
    Slice.len_val _
  cases reply with
  | None =>
    refine ⟨s, (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr s).mpr
        (.none rfl), rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, (fun _ => ⟨rfl, rfl⟩), (fun h => absurd rfl h)⟩
  | Advise => exact absurd rfl quiet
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
      { ends := ends, seq := sq, ack := 0#u32, flags := arrive.RST, syn_mss := 0#u16, tos := tos, hop_limit := hop,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
    obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
      (by rw [usize_max_eq]; simp; omega))
    have hplen : p1.length = ((owedLaw laws).view s.owed).length := by simp [Slice.length, hp1v]
    have hv : (owedLaw laws).view (back p1) = p1 := hback p1 hplen
    have hvp : ((owedLaw laws).view (back p1)).val = ((owedLaw laws).view s.owed).val.set at1.val item := by
      rw [hv, hp1v]; simp [Slice.set, Slice.setAtNat]
    refine ⟨{ s with owed := back p1, owed_len := len1 },
      (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
        (.reset (r := (true, _)) rfl
          (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hp1 hlen1)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hv, hplen], (fun h => by cases h), fun _ => ?_⟩
    refine ⟨by simpa using hlen1v, ?_, item, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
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
      { ends := ends, seq := 0#u32, ack := ak, flags := arrive.RST ||| arrive.ACK, syn_mss := 0#u16, tos := tos, hop_limit := hop,
        ts_present := ts_present, ts_val := ts_val, ts_ecr := ts_ecr }
    obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (Slice.update_spec ((owedLaw laws).view s.owed) at1 item hat1_lt)
    obtain ⟨len1, hlen1, hlen1v⟩ := ok_of_spec (UScalar.add_spec (x := s.owed_len) (y := 1#usize)
      (by rw [usize_max_eq]; simp; omega))
    have hplen : p1.length = ((owedLaw laws).view s.owed).length := by simp [Slice.length, hp1v]
    have hv : (owedLaw laws).view (back p1) = p1 := hback p1 hplen
    have hvp : ((owedLaw laws).view (back p1)).val = ((owedLaw laws).view s.owed).val.set at1.val item := by
      rw [hv, hp1v]; simp [Slice.set, Slice.setAtNat]
    refine ⟨{ s with owed := back p1, owed_len := len1 },
      (TcpEffect.owe_with_ts_effect mem s ends _ tos hop ts_present ts_val ts_ecr _).mpr
        (.resetAck (r := (true, _)) rfl
          (.queued hmut hroom hat0 (by unfold TcpEffect.wrapAt; exact hat1) hp1 hlen1)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by rw [hv, hplen], (fun h => by cases h), fun _ => ?_⟩
    refine ⟨by simpa using hlen1v, ?_, item, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl⟩⟩
    · intro k hk
      have hne : (s.owed_start.val + k) % ((owedLaw laws).view s.owed).length ≠ at1.val := by
        rw [hat1m]; exact mod_add_ne hstart hk hlen
      simp only [hvp, List.getElem?_set_ne (Ne.symm hne)]
    · rw [← hat1m, hvp, List.getElem?_set_self (by simpa [Slice.length] using hat1_lt)]

theorem owe_with_ts_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    (ends : conn.Ends) (reply : arrive.Reply) (tos : U8) (hop : Option U8)
    (ts_present : Bool) (ts_val ts_ecr : U32)
    (quiet : reply ≠ .Advise := by nofun) :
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
           | .Advise => False
           | .Reset sq => item.seq = sq ∧ item.ack = 0#u32 ∧ item.flags = arrive.RST
           | .ResetAck ak => item.seq = 0#u32 ∧ item.ack = ak ∧ item.flags = (arrive.RST ||| arrive.ACK))) := by
  obtain ⟨s', run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hnone, hsome⟩ :=
    owe_with_ts_spec_full laws s hcap_pos hcap_ok hstart hlen ends reply tos hop ts_present ts_val ts_ecr quiet
  refine ⟨s', run, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hnone, fun hr => ?_⟩
  obtain ⟨hgrow, hkeep, item, hread, e1, e2, e3, e4, e5, e6, -, arm⟩ := hsome hr
  exact ⟨hgrow, hkeep, item, hread, e1, e2, e3, e4, e5, e6, arm⟩

/-- The slot `owe_with_ts` writes holds an item with no MSS option (`syn_mss` is 0). -/
theorem owe_with_ts_item_syn_mss {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val < ((owedLaw laws).view s.owed).length)
    {ends : conn.Ends} {reply : arrive.Reply} {tos : U8} {hop : Option U8}
    {ts_present : Bool} {ts_val ts_ecr : U32}
    (run : Tcp.owe_with_ts mem s ends reply tos hop ts_present ts_val ts_ecr = ok s')
    (hr : reply ≠ .None) {item : Owed}
    (read : ((owedLaw laws).view s'.owed).val[(s.owed_start.val + s.owed_len.val) %
      ((owedLaw laws).view s.owed).length]? = some item)
    (quiet : reply ≠ .Advise := by nofun) :
    item.syn_mss = 0#u16 := by
  obtain ⟨s2, run2, -, -, -, -, -, -, -, -, -, -, -, -, hsome⟩ :=
    owe_with_ts_spec_full laws s hcap_pos hcap_ok hstart hlen ends reply tos hop ts_present ts_val ts_ecr quiet
  rw [run] at run2
  cases ok_inj run2
  obtain ⟨-, -, item2, read2, -, -, -, -, -, -, mss, -⟩ := hsome hr
  rw [read] at read2
  cases Option.some.inj read2
  exact mss

theorem rowMatchesInc_of_toHostLog_eq {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (heq : toHostLog l' = toHostLog l)
    (h : RowMatchesInc deviceMtu lwB lwE l nm row inc) :
    RowMatchesInc deviceMtu lwB lwE l' nm row inc :=
  { h with
    in_names := by rw [heq]; exact h.in_names
    listen_sync := fun hs => by rw [heq]; exact h.listen_sync hs
    passive_binding_sync := by rw [heq]; exact h.passive_binding_sync
    syn_recv_listen_carried := fun h1 h2 => by
      rw [heq]; exact h.syn_recv_listen_carried h1 h2 }

end TcpLayerTopHandshakeSpecs
