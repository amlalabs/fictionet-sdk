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
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Conn.MatchesName
import TcpLayer.Effect.Tcp.AddressesOf
import TcpLayer.Effect.Tcp.After
import TcpLayer.Effect.Tcp.BoundTo
import TcpLayer.Effect.Tcp.BoundToPeer
import TcpLayer.Effect.Tcp.MatchesPeer
import TcpLayer.Effect.Tcp.MatchesPeerEarly
import TcpLayer.Effect.Tcp.MatchesRow
import TcpLayer.Effect.Tcp.SameEnds
import TcpLayer.Effect.Tcp.TcpStateOf
import TcpLayer.Effect.Tcp.TcpStatusOf
import TcpLayer.Effect.Tcp.HostStatus
import TcpLayer.Effect.Tcp.RowReusable
import TcpLayer.Effect.Tcp.CookieWaits
import TcpLayer.Effect.Tcp.CookieWaitsLoop
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSpecs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! # Phase 1 (`Handshake`) per-function `*_spec` lemmas and no-op steppers

Thin per-function specifications for the host-level helpers used by
`MeetsRfc` (`find_for`, `connection`, `connect_conflicts`,
`cookie_waits`, `row_reusable`, `owe_with`,
`host_status`), using named field projections only (`s.field`, `{ s with ... }`),
plus reusable `TcpTopRel` / `OnTime` preservation for host-level events that
leave `toHostLog` and `owedQueue` unchanged (`unmatchedPath`, `unmatchedIcmp`,
`hostRefused`, `localSetting`).
-/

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
  simp only [TcpEffect.same_ends_eq]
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
    | V4 _ d => exact ⟨decide (a = d), by simp [TcpEffect.bound_to_peer_eq], by simp⟩
    | V6 _ _ => exact ⟨false, by simp [TcpEffect.bound_to_peer_eq], by simp⟩
  | V6 a =>
    cases net with
    | V4 _ _ => exact ⟨false, by simp [TcpEffect.bound_to_peer_eq], by simp⟩
    | V6 _ d => exact ⟨decide (a = d), by simp [TcpEffect.bound_to_peer_eq], by simp⟩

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
  simp only [TcpEffect.matches_peer_eq]
  cases hst : row.incarnation.state with
  | Closed =>
    refine ⟨Match.No, by simp [TcpEffect.matches_peer_early_eq], ?_, ?_⟩
    · simp [MatchesPeerConn, HasFourTuple, hst]
    · simp [MatchesPeerListen, hst]
  | Listen =>
    obtain ⟨b1, hb1, hb1_iff⟩ := bound_to_peer_spec row.bound net
    simp only [bind_ok, ↓reduceIte, TcpEffect.matches_peer_early_eq, hb1]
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
    simp only [bind_ok, ↓reduceIte, TcpEffect.matches_peer_early_eq, Bool.false_eq_true]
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

/-! ## `Tcp.connection` -/

theorem matches_row_conn_spec {B E : Type} (row : conn.Conn B E) (ends : conn.Ends) :
    ∃ m, matches_row row ends = ok m ∧
      (m = Match.Connection ↔ HasFourTuple row.incarnation.state ∧ row.incarnation.ends = ends) := by
  simp only [TcpEffect.matches_row_eq]
  cases hst : row.incarnation.state with
  | Closed =>
    exact ⟨Match.No, by simp, by simp [HasFourTuple, hst]⟩
  | Listen =>
    obtain ⟨b1, hb1⟩ : ∃ b1, bound_to row.bound ends.network = ok b1 := by
      simp only [TcpEffect.bound_to_eq]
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

variable {M Bf Rn Rw Ow : Type}

/-! ## `Tcp.row_reusable`, `Tcp.cookie_waits`, `Tcp.owe_with`, `Tcp.host_status` -/

theorem row_reusable_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) :
    ∃ b, Tcp.row_reusable mem s at_ = ok b ∧
      (b = true ↔ ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) ∧
        s.generation ≠ core.num.U64.MAX ∧
        row.reports.pending = false ∧
        (row.reset ≠ conn.Reset.None → s.owed_len.val < ((owedLaw laws).view s.owed).length)) := by
  simp only [TcpEffect.Tcp.row_reusable_eq]
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows at_
  rw [ho, bind_ok]
  cases o with
  | none =>
    exact ⟨false, rfl, by simp⟩
  | some row =>
    dsimp only
    by_cases hbad : ((s.generation = core.num.U64.MAX) || row.reports.pending) = true
    · simp only [hbad, ↓reduceIte]
      have hbad' : s.generation = core.num.U64.MAX ∨ row.reports.pending = true := by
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
      have hok_gr : s.generation ≠ core.num.U64.MAX ∧ row.reports.pending = false := by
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

/-- One of the `count` places of `places` from the place `at_` on, around the end, owes a SYN,ACK
to `ends`. -/
def CookieFor (places : List Owed) (ends : conn.Ends) (at_ count : Nat) : Prop :=
  ∃ k, k < count ∧ ∃ item, places[(at_ + k) % places.length]? = some item ∧
    (Flags.ofNat item.flags.val).syn = true ∧ item.ends = ends

/-- The first place, or one of the places from the next on. -/
theorem cookieFor_succ {places : List Owed} {ends : conn.Ends} {at_ next count : Nat} {first : Owed}
    (inside : at_ < places.length) (here : places[at_]? = some first)
    (step : next = (at_ + 1) % places.length) :
    CookieFor places ends at_ (count + 1) ↔
      (Flags.ofNat first.flags.val).syn = true ∧ first.ends = ends ∨ CookieFor places ends next count := by
  have shift (k : Nat) : (next + k) % places.length = (at_ + (k + 1)) % places.length := by
    rw [step, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]
  constructor
  · rintro ⟨k, below, item, held, same⟩
    cases k with
    | zero =>
      rw [Nat.add_zero, Nat.mod_eq_of_lt inside, here] at held
      exact .inl (Option.some.inj held ▸ same)
    | succ k => exact .inr ⟨k, by omega, item, by rw [shift]; exact held, same⟩
  · rintro (same | ⟨k, below, item, held, same⟩)
    · exact ⟨0, by omega, first, by rw [Nat.add_zero, Nat.mod_eq_of_lt inside]; exact here, same⟩
    · exact ⟨k + 1, by omega, item, by rw [← shift]; exact held, same⟩

private theorem cookie_waits_loop_spec (ends : conn.Ends) (places : Slice Owed)
    (size limit : Usize) (hsize : size.val = places.length) (hsize_ok : size.val ≤ Usize.max / 2)
    (hlim : limit.val ≤ size.val) (fuel : Nat) (at_ seen : Usize)
    (hfuel : limit.val - seen.val ≤ fuel) (hat : at_.val < size.val) :
    ∃ b, Tcp.cookie_waits_loop ends places size at_ seen limit = ok b ∧
      (b = true ↔ CookieFor places.val ends at_.val (limit.val - seen.val)) := by
  induction fuel generalizing at_ seen with
  | zero =>
    rw [TcpEffect.Tcp.cookie_waits_loop_eq]
    have hge : ¬ (seen < limit) := fun h => by have : seen.val < limit.val := h; omega
    exact ⟨false, by simp [hge], by
      rw [show limit.val - seen.val = 0 by omega]; simp [CookieFor]⟩
  | succ fuel ih =>
    rw [TcpEffect.Tcp.cookie_waits_loop_eq]
    by_cases hlt : seen < limit
    · simp only [hlt, ↓reduceIte]
      have hs_lt : seen.val < limit.val := hlt
      have hsize_pos : 0 < size.val := by omega
      have cap : places.val.length = size.val := hsize.symm
      have inside : at_.val < places.val.length := by rw [cap]; exact hat
      obtain ⟨o, ho, holds⟩ := ok_of_spec (Slice.index_usize_spec places at_ inside)
      have here : places.val[at_.val]? = some o := by
        rw [holds]; exact List.getElem?_eq_getElem inside
      rw [ho, bind_ok]
      rw [show arrive.has o.flags arrive.SYN = ok (Flags.ofNat o.flags.val).syn from
        TcpLayerHas.has_bit _ _ 1 (by simp [arrive.SYN_eq]), bind_ok]
      obtain ⟨b, hb, same⟩ := same_ends_spec o.ends ends
      obtain ⟨n1, hn1, hn1v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize)
        (by rw [usize_max_eq]; simp; omega))
      have n1v : n1.val = at_.val + 1 := by simpa using hn1v
      have hafter : ∃ a1, after at_ size = ok a1 ∧ a1.val < size.val ∧
          a1.val = (at_.val + 1) % places.val.length := by
        simp only [TcpEffect.after_eq]; rw [hn1, bind_ok]
        by_cases below : n1 < size
        · have lt : n1.val < size.val := below
          exact ⟨n1, by simp [below], lt, by rw [cap, Nat.mod_eq_of_lt (by omega), n1v]⟩
        · have past : ¬ n1.val < size.val := below
          exact ⟨0#usize, by simp [below], by simpa using hsize_pos, by
            rw [cap, show at_.val + 1 = size.val by omega, Nat.mod_self]; rfl⟩
      obtain ⟨a1, ha1, ha1_lt, step⟩ := hafter
      obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := seen) (y := 1#usize)
        (by rw [usize_max_eq]; simp; omega))
      have s1v : s1.val = seen.val + 1 := by simpa using hs1v
      have split := cookieFor_succ (ends := ends) (count := limit.val - s1.val) inside here step
      rw [show limit.val - s1.val + 1 = limit.val - seen.val by omega] at split
      obtain ⟨found, run, rest⟩ := ih a1 s1 (by omega) ha1_lt
      rw [hb, bind_ok, ha1, bind_ok, hs1, bind_ok, run]
      refine ⟨(Flags.ofNat o.flags.val).syn && b || found, ?_, ?_⟩
      · cases (Flags.ofNat o.flags.val).syn <;> cases b <;> rfl
      · rw [Bool.or_eq_true, Bool.and_eq_true, same, rest, split]
    · have hge : ¬ seen.val < limit.val := hlt
      exact ⟨false, by simp [hlt], by
        rw [show limit.val - seen.val = 0 by omega]; simp [CookieFor]⟩

/-- `Tcp.cookie_waits` says whether a queued SYN,ACK goes to `ends`. -/
theorem cookie_waits_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (ends : conn.Ends)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (start : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (count : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    ∃ b, Tcp.cookie_waits mem s ends = ok b ∧
      (b = true ↔
        CookieFor ((owedLaw laws).view s.owed).val ends s.owed_start.val s.owed_len.val) := by
  simp only [TcpEffect.Tcp.cookie_waits_eq]
  rw [(owedLaw laws).as_ref, bind_ok]
  have size := Slice.len_val ((owedLaw laws).view s.owed)
  have nonempty : Slice.len ((owedLaw laws).view s.owed) ≠ 0#usize := fun zero => by
    have none_ : 0 = ((owedLaw laws).view s.owed).length := by rw [zero] at size; exact size
    omega
  have startLt : s.owed_start < Slice.len ((owedLaw laws).view s.owed) := by
    show s.owed_start.val < _; rw [size]; exact start
  have limit : (if s.owed_len < Slice.len ((owedLaw laws).view s.owed) then ok s.owed_len
      else ok (Slice.len ((owedLaw laws).view s.owed))) = ok s.owed_len := by
    split
    · rfl
    · rename_i full
      have full : ¬ s.owed_len.val < (Slice.len ((owedLaw laws).view s.owed)).val := full
      rw [UScalar.eq_of_val_eq
        (show (Slice.len ((owedLaw laws).view s.owed)).val = s.owed_len.val by omega)]
  simp only [nonempty, startLt, ↓reduceIte, bind_ok]
  rw [limit, bind_ok]
  simpa using cookie_waits_loop_spec ends ((owedLaw laws).view s.owed) _ s.owed_len size
    (by rw [size]; exact hcap_ok) (by rw [size]; exact count) s.owed_len.val s.owed_start 0#usize
    (by simp) startLt

/-- STATUS of a row (`tcp_status_of`): `None` in CLOSED; otherwise the row's state, its
octets and its sockets. -/
theorem tcp_status_of_spec {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    (row : conn.Conn Bf Rn) (hwf : RingWf (bufLaw laws) row.send_buffer) :
    ∃ o, tcp_status_of mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row = ok o ∧
      (row.incarnation.state = .Closed → o = none) ∧
      (row.incarnation.state ≠ .Closed → ∃ st, tcp_state_of row.incarnation.state = ok (some st) ∧
        ∃ status, o = some status ∧ status.state = st) := by
  have hroom : ∃ rm, ring.Ring.room mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer = ok rm := by
    rw [TcpEffect.room_lawful (bufLaw laws)]
    obtain ⟨rm, hrm, -, -⟩ := ok_of_spec
      (UScalar.sub_spec (x := Slice.len ((bufLaw laws).view row.send_buffer.storage))
        (y := row.send_buffer.len) (by rw [Slice.len_val]; exact hwf.2.1))
    exact ⟨rm, hrm⟩
  obtain ⟨rm, hrm⟩ := hroom
  obtain ⟨la, ra, haddr⟩ := TcpEffect.addresses_of_returns (TcpEffect.statusNetwork row)
  by_cases gone : row.incarnation.state = .Closed
  · exact ⟨none, TcpEffect.tcp_status_of_closed _ _ row gone, fun _ => rfl, fun live => absurd gone live⟩
  · obtain ⟨st, hst⟩ : ∃ st, tcp_state_of row.incarnation.state = ok (some st) := by
      cases at_ : row.incarnation.state <;> first | exact absurd at_ gone | exact ⟨_, TcpEffect.tcp_state_of_eq _⟩
    exact ⟨_, TcpEffect.tcp_status_of_live _ _ row hst haddr hrm, fun h => absurd h gone,
      fun _ => ⟨st, hst, _, rfl, rfl⟩⟩

theorem host_status_spec {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.send_buffer) :
    ∃ ans, Tcp.host_status mem s nm = ok ans ∧
      ((∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
          TcpEffect.ownsName row nm.generation ∧ row.incarnation.state ≠ .Closed ∧
          ∃ st, tcp_state_of row.incarnation.state = ok (some st) ∧
            ∃ status, status.state = st ∧ ans = .Status status) ∨
       ((mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none ∨
          ∃ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) ∧
            (¬ TcpEffect.ownsName row nm.generation ∨ row.incarnation.state = .Closed)) ∧
        ans = .Refused .ConnectionDoesNotExist)) := by
  simp only [TcpEffect.Tcp.host_status_eq]
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows nm.row
  cases o with
  | none =>
    exact ⟨.Refused .ConnectionDoesNotExist, by rw [ho, bind_ok], Or.inr ⟨Or.inl ho, rfl⟩⟩
  | some row =>
    have guard := TcpEffect.matchesName_iff row nm.generation
    by_cases owned : TcpEffect.ownsName row nm.generation
    swap
    · have stale := Bool.eq_false_of_not_eq_true (fun h => owned (guard.mp h))
      exact ⟨.Refused .ConnectionDoesNotExist,
        by rw [ho, bind_ok]; simp [conn.Conn.matches_name_eq, stale],
        Or.inr ⟨Or.inr ⟨row, ho, Or.inl owned⟩, rfl⟩⟩
    · have current := guard.mpr owned
      obtain ⟨os, hos, hcl, hlive⟩ := tcp_status_of_spec laws row (hwf row ho)
      by_cases hst : row.incarnation.state = .Closed
      · rw [hcl hst] at hos
        exact ⟨.Refused .ConnectionDoesNotExist, by rw [ho, bind_ok]; simp [conn.Conn.matches_name_eq, current, hos],
          Or.inr ⟨Or.inr ⟨row, ho, Or.inr hst⟩, rfl⟩⟩
      · obtain ⟨st, hst_eq, status, rfl, hstate⟩ := hlive hst
        exact ⟨.Status status, by rw [ho, bind_ok]; simp [conn.Conn.matches_name_eq, current, hos],
          Or.inl ⟨row, ho, owned, hst, st, hst_eq, status, hstate, rfl⟩⟩

/-! ## Reusable no-op `CallsEv` steppers (`unmatchedPath`, `unmatchedIcmp`, `hostRefused`, `localSetting`) -/

theorem nonDecreasing_snoc_ev {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {ev : CallsEv Msg} {t : Nat}
    (hnd : NonDecreasing l) (ht : ev.time = some t)
    (hle : (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ t) :
    NonDecreasing (l ++ [ev]) := by
  unfold NonDecreasing at hnd ⊢
  rw [List.pairwise_append]
  refine ⟨hnd, List.pairwise_singleton _ _, fun a ha b hb ta tb hta htb => ?_⟩
  rw [List.mem_singleton] at hb; subst hb
  rw [ht] at htb; cases htb
  exact Nat.le_trans
    (latest_ge_of_mem (cfgOf := tcpLocalConfigOf receiveBytes deviceMtu) (secret := key)
      (tolPpm := 0) (cfg := tcpEndpointConfig) ha hta) hle

theorem latest_append_snoc {receiveBytes : Usize} {key : Std.Array U8 32#usize}
    (l : List (CallsEv Msg)) (ev : CallsEv Msg) :
    (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest l ≤ (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)).latest (l ++ [ev]) := by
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
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (hsub : ∀ e, e ∈ l₁ → e ∈ l₂)
    (h : IncFinishedCalls cfgOf secret tolPpm cfg l₁ nm c staleOffer handedOff) :
    IncFinishedCalls cfgOf secret tolPpm cfg l₂ nm c staleOffer handedOff := by
  obtain ⟨net, hnet, hunt, hack, howed, hpab, hfinAck, htw, hnop, hcl, hab, hret, hact⟩ := h
  exact ⟨net, hnet, hunt, ackDeadlinesOkCalls_mono hsub hack, howed, hpab,
    finishedAckOkCalls_mono hsub hfinAck, htw, hnop, hcl, hab, hret, hact⟩

theorem incLive_mono {M : Type} {P Q : Inc M → Prop} (himp : ∀ c, P c → Q c)
    (cs : List (Inc M)) (h : IncLive P cs) : IncLive Q cs := by
  induction cs with
  | nil => trivial
  | cons c rest ih => exact ⟨fun hns => himp c (h.1 hns), ih h.2⟩

/-- Check unmatched ICMP events in a prefix and in its appended suffix. -/
theorem unmatchedIcmpOk_append_iff {pre post : List (CallsEv Msg)}
    {receiveBytes : Usize} {key : Std.Array U8 32#usize} :
    UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (pre ++ post) (tcpCookieTags cookieKey) ↔
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig pre (tcpCookieTags cookieKey) ∧
      ∀ i t e, post[i]? = some (.unmatchedIcmp t e) → e.protocol = 6 →
        ∀ pair, icmpQuotedPair e = some pair →
          ∀ cs, HostReads (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
            (toHostLog (pre ++ post.take i)) cs (tcpCookieTags cookieKey) →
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
    UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig
        ((pre ++ [ev]) ++ post) (tcpCookieTags cookieKey) ↔
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (pre ++ post) (tcpCookieTags cookieKey) ∧
      UnmatchedIcmpOk (tcpLocalConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (pre ++ [ev]) (tcpCookieTags cookieKey) := by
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

end TcpLayerTopHandshakeSpecs
