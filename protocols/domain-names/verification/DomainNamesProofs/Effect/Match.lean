module

public import DomainNamesProofs.Effect.SyntaxBase
import all FictionetProtoDomainNames.Groups.PresentedIdentifiers
import all FictionetProtoDomainNames.Groups.SanEncoding
import all FictionetProtoDomainNames.Groups.certificate_label_match
import all FictionetProtoDomainNames.Groups.certificate_name_match_loop_body
import all FictionetProtoDomainNames.Groups.dns_id_match

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_proto_domain_names

namespace DomainNamesProofs.Effect

set_option backward.isDefEq.respectTransparency false

/-! ## Certificate name matching and Common Name fallback -/

def certLabelMatch (leftmost : Bool) (p r : List U8) : Bool :=
  if p == [42#u8] then leftmost else caseEq p r

def certNamesMatch : Bool → List (List U8) → List (List U8) → Bool
  | _, [], [] => true
  | leftmost, p :: ps, r :: rs => certLabelMatch leftmost p r && certNamesMatch false ps rs
  | _, _, _ => false

theorem certNamesMatch_step (leftmost : Bool) (p r : List U8) :
    certNamesMatch leftmost (splitByte 46#u8 p) (splitByte 46#u8 r) =
      let pHead := p.takeWhile (fun b => b.val != 46)
      let rHead := r.takeWhile (fun b => b.val != 46)
      certLabelMatch leftmost pHead rHead &&
        if pHead.length < p.length then
          if rHead.length < r.length then
            certNamesMatch false
              (splitByte 46#u8 (p.drop (pHead.length + 1)))
              (splitByte 46#u8 (r.drop (rHead.length + 1)))
          else false
        else decide (rHead.length = r.length) := by
  rw [splitByte_step 46#u8 p, splitByte_step 46#u8 r]
  simp only [show (46#u8).val = 46 from rfl]
  have hpLen := (List.takeWhile_prefix (fun b : U8 => b.val != 46) (l := p)).length_le
  have hrLen := (List.takeWhile_prefix (fun b : U8 => b.val != 46) (l := r)).length_le
  by_cases hp : (p.takeWhile (fun b => b.val != 46)).length < p.length
  · by_cases hr : (r.takeWhile (fun b => b.val != 46)).length < r.length
    · simp [hp, hr, certNamesMatch]
    · simp only [hp, hr, ↓reduceIte, certNamesMatch]
      cases hs : splitByte 46#u8 (p.drop ((p.takeWhile (fun b => b.val != 46)).length + 1)) with
      | nil => exact absurd hs (splitByte_nonempty _ _)
      | cons _ _ => simp [certNamesMatch]
  · by_cases hr : (r.takeWhile (fun b => b.val != 46)).length < r.length
    · have hne : (r.takeWhile (fun b => b.val != 46)).length ≠ r.length := by omega
      simp only [hp, hr, ↓reduceIte, decide_eq_false hne]
      cases hs : splitByte 46#u8 (r.drop ((r.takeWhile (fun b => b.val != 46)).length + 1)) with
      | nil => exact absurd hs (splitByte_nonempty _ _)
      | cons _ _ => simp [certNamesMatch]
    · have heq : (r.takeWhile (fun b => b.val != 46)).length = r.length := by omega
      simp [hp, heq, certNamesMatch]

def dnsIdMatchEval (p r : List U8) : Bool :=
  isHostName r && decide (p.length ≤ 253) &&
    certNamesMatch true (splitByte 46#u8 p) (splitByte 46#u8 r)

def presenceBool : fictionet_proto_domain_names.Presence → Bool
  | .Absent => false
  | .Present => true

def anySanPresent (ids : fictionet_proto_domain_names.PresentedIdentifiers) : Bool :=
  presenceBool ids.dns_id || presenceBool ids.srv_id ||
    presenceBool ids.uri_id || presenceBool ids.supported_application_id

theorem certificate_label_match_effect (p r : Slice U8) (i last j stop : Usize)
    (hp : i.val ≤ last.val ∧ last.val ≤ p.val.length)
    (hr : j.val ≤ stop.val ∧ stop.val ≤ r.val.length) :
    fictionet_proto_domain_names.certificate_label_match p r i last j stop =
      ok (certLabelMatch (i.val == 0)
        ((p.val.drop i.val).take (last.val - i.val))
        ((r.val.drop j.val).take (stop.val - j.val))) := by
  obtain ⟨size, hs, hsv⟩ := sub_ok last i hp.1
  obtain ⟨left, hl, hlv⟩ := range_index p i last hp.1 hp.2
  obtain ⟨right, hh, hhv⟩ := range_index r j stop hr.1 hr.2
  have hlen : ((p.val.drop i.val).take (last.val - i.val)).length = last.val - i.val := by
    simp only [List.length_take, List.length_drop]; omega
  have hz : decide (i = 0#usize) = (i.val == 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]; scalar_tac
  unfold fictionet_proto_domain_names.certificate_label_match
  simp only [hs, bind_ok]
  by_cases hd : last.val - i.val = 1
  · have hd' : size = 1#usize := by scalar_tac
    have hi : i.val < p.val.length := by omega
    have hx := index_at p i hi
    have hpview : (p.val.drop i.val).take (last.val - i.val) = [p.val[i.val]] := by
      rw [hd, List.drop_eq_getElem_cons hi]; rfl
    have hstar : (p.val[i.val] = 42#u8) ↔ [p.val[i.val]] = [42#u8] := by simp
    simp only [hd', ↓reduceIte, hx, bind_ok]
    by_cases hc : p.val[i.val] = 42#u8
    · simp only [hc, ↓reduceIte, hz, certLabelMatch, hpview, beq_self_eq_true]
    · have hc' : [p.val[i.val]] ≠ [42#u8] := fun he => hc (hstar.mpr he)
      simp only [hc, ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst, hl, hh,
        case_equal_effect, bind_ok, hlv, hhv, certLabelMatch, hpview,
        beq_eq_false_iff_ne.mpr hc', Bool.false_eq_true]
  · have hd' : size ≠ 1#usize := by scalar_tac
    have hn : (p.val.drop i.val).take (last.val - i.val) ≠ [42#u8] := by
      intro he
      have hlength := congrArg List.length he
      simp only [hlen, List.length_singleton] at hlength
      exact hd hlength
    simp only [hd', ↓reduceIte, Slice.index_SliceIndexRangeUsizeSliceInst, hl, hh,
      case_equal_effect, bind_ok, hlv, hhv, certLabelMatch,
      beq_eq_false_iff_ne.mpr hn, Bool.false_eq_true]

/-- Outcome of one step of `certificate_name_match_loop`. -/
structure MatchLoopBodyOutcome (p r : Slice U8) (i j : Usize) where
  last : Usize
  stop : Usize
  lastVal : last.val = i.val + ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length
  stopVal : stop.val = j.val + ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length
  bodyEq : fictionet_proto_domain_names.certificate_name_match_loop.body p r i j =
    if certLabelMatch (i.val == 0)
        ((p.val.drop i.val).takeWhile (fun b => b.val != 46))
        ((r.val.drop j.val).takeWhile (fun b => b.val != 46)) then
      if last = Slice.len p then ok (done (decide (stop = Slice.len r)))
      else if stop = Slice.len r then ok (done false)
      else do
        let next ← last + 1#usize
        let other ← stop + 1#usize
        ok (cont (next, other))
    else ok (done false)

theorem certificate_name_match_loop_body_effect (p r : Slice U8) (i j : Usize)
    (hi : i.val ≤ p.val.length) (hj : j.val ≤ r.val.length) :
    Nonempty (MatchLoopBodyOutcome p r i j) := by
  obtain ⟨bp⟩ := boundary_effect p i 46#u8 hi
  obtain ⟨br⟩ := boundary_effect r j 46#u8 hj
  refine ⟨{
    last := bp.last
    stop := br.last
    lastVal := by simpa using bp.lastVal
    stopVal := by simpa using br.lastVal
    bodyEq := ?_
  }⟩
  simp only [fictionet_proto_domain_names.certificate_name_match_loop.body, bp.call, br.call,
    bind_ok, certificate_label_match_effect p r i bp.last j br.last ⟨bp.geStart, bp.leLen⟩
      ⟨br.geStart, br.leLen⟩, bp.sliceEq, br.sliceEq]
  rfl

theorem certificate_name_match_loop_effect (p r : Slice U8) (i j : Usize)
    (hi : i.val ≤ p.val.length) (hj : j.val ≤ r.val.length) :
    fictionet_proto_domain_names.certificate_name_match_loop p r i j =
      ok (certNamesMatch (i.val == 0)
        (splitByte 46#u8 (p.val.drop i.val)) (splitByte 46#u8 (r.val.drop j.val))) := by
  generalize hk : p.val.length - i.val = k
  induction k using Nat.strong_induction_on generalizing i j with
  | _ k ih =>
    obtain ⟨m⟩ := certificate_name_match_loop_body_effect p r i j hi hj
    have hpLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := p.val.drop i.val)).length_le
    have hrLength := (List.takeWhile_prefix (fun b : U8 => b.val != 46)
      (l := r.val.drop j.val)).length_le
    have hpBounds : i.val ≤ m.last.val ∧ m.last.val ≤ p.val.length := by
      simp only [List.length_drop] at hpLength; have := m.lastVal; omega
    have hrBounds : j.val ≤ m.stop.val ∧ m.stop.val ≤ r.val.length := by
      simp only [List.length_drop] at hrLength; have := m.stopVal; omega
    rw [fictionet_proto_domain_names.certificate_name_match_loop, loop]
    dsimp only
    rw [m.bodyEq, certNamesMatch_step]
    by_cases hc : certLabelMatch (i.val == 0)
        ((p.val.drop i.val).takeWhile (fun b => b.val != 46))
        ((r.val.drop j.val).takeWhile (fun b => b.val != 46)) = true
    · simp only [hc, ↓reduceIte, Bool.true_and]
      by_cases hpEnd : m.last = Slice.len p
      · have hlast : m.last.val = p.val.length := by scalar_tac
        have hpFull : ¬ ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length <
            (p.val.drop i.val).length := by
          simp only [List.length_drop]; have := m.lastVal; omega
        have he : (m.stop = Slice.len r) ↔
            ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length =
              (r.val.drop j.val).length := by
          constructor
          · intro he
            have hstop : m.stop.val = r.val.length := by scalar_tac
            simp only [List.length_drop]; have := m.stopVal; omega
          · intro he
            apply UScalar.eq_of_val_eq
            simp only [List.length_drop] at he
            have := m.stopVal; scalar_tac
        simp only [hpEnd, hpFull, ↓reduceIte, bind_ok, he]
      · have hlast : m.last.val < p.val.length := by
          have hn : m.last.val ≠ p.val.length := fun he => hpEnd (UScalar.eq_of_val_eq (by scalar_tac))
          omega
        have hpMore : ((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length <
            (p.val.drop i.val).length := by
          simp only [List.length_drop]; have := m.lastVal; omega
        simp only [hpEnd, hpMore, ↓reduceIte]
        by_cases hrEnd : m.stop = Slice.len r
        · have hstop : m.stop.val = r.val.length := by scalar_tac
          have hrFull : ¬ ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length <
              (r.val.drop j.val).length := by
            simp only [List.length_drop]; have := m.stopVal; omega
          simp only [hrEnd, hrFull, ↓reduceIte, bind_ok]
        · have hstop : m.stop.val < r.val.length := by
            have hn : m.stop.val ≠ r.val.length := fun he => hrEnd (UScalar.eq_of_val_eq (by scalar_tac))
            omega
          have hrMore : ((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length <
              (r.val.drop j.val).length := by
            simp only [List.length_drop]; have := m.stopVal; omega
          simp only [hrEnd, hrMore, ↓reduceIte]
          obtain ⟨next, hn, hnv⟩ := add_one m.last (by scalar_tac)
          obtain ⟨other, ho, hov⟩ := add_one m.stop (by scalar_tac)
          simp only [hn, ho, bind_ok]
          rw [← fictionet_proto_domain_names.certificate_name_match_loop,
            ih (p.val.length - next.val) (by omega) next other (by omega) (by omega) rfl]
          have hpDrop : (p.val.drop i.val).drop
              (((p.val.drop i.val).takeWhile (fun b => b.val != 46)).length + 1) =
                p.val.drop next.val := by
            rw [List.drop_drop]; congr 1; have := m.lastVal; omega
          have hrDrop : (r.val.drop j.val).drop
              (((r.val.drop j.val).takeWhile (fun b => b.val != 46)).length + 1) =
                r.val.drop other.val := by
            rw [List.drop_drop]; congr 1; have := m.stopVal; omega
          have hz : (next.val == 0) = false := by simp [show next.val ≠ 0 by omega]
          rw [hpDrop, hrDrop, hz]
    · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte,
        bind_ok, Bool.false_and]

theorem certificate_name_match_effect (p r : Slice U8) :
    fictionet_proto_domain_names.certificate_name_match p r =
      ok (certNamesMatch true (splitByte 46#u8 p.val) (splitByte 46#u8 r.val)) := by
  simpa [fictionet_proto_domain_names.certificate_name_match] using
    certificate_name_match_loop_effect p r 0#usize 0#usize (by simp) (by simp)

theorem dns_id_match_effect (p r : Slice U8) :
    fictionet_proto_domain_names.dns_id_match p r = ok (dnsIdMatchEval p.val r.val) := by
  simp only [fictionet_proto_domain_names.dns_id_match, host_name_effect, bind_ok, dnsIdMatchEval]
  by_cases hr : isHostName r.val = true
  · simp only [hr, ↓reduceIte, Bool.true_and]
    by_cases hp : p.val.length ≤ 253
    · have hs : ¬ Slice.len p > 253#usize := by scalar_tac
      simp only [hs, hp, ↓reduceIte, decide_true, Bool.true_and, certificate_name_match_effect]
    · have hs : Slice.len p > 253#usize := by scalar_tac
      simp only [hs, hp, ↓reduceIte, decide_false, Bool.false_and]
  · simp only [Bool.eq_false_iff.mpr hr, Bool.false_eq_true, ↓reduceIte, Bool.false_and]

theorem common_name_match_effect (allow : Bool)
    (ids : fictionet_proto_domain_names.PresentedIdentifiers) (cn reference : Slice U8) :
    fictionet_proto_domain_names.common_name_match allow ids cn reference =
      ok (allow && !anySanPresent ids && dnsIdMatchEval cn.val reference.val) := by
  obtain ⟨dns, srv, uri, application⟩ := ids
  cases allow <;> cases dns <;> cases srv <;> cases uri <;> cases application <;>
    simp only [fictionet_proto_domain_names.common_name_match, anySanPresent, presenceBool,
      dns_id_match_effect, bind_ok, Bool.or_self, Bool.or_false, Bool.or_true,
      Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_false,
      Bool.and_true, Bool.false_eq_true, ↓reduceIte]

theorem certificate_dns_name_effect (identity : fictionet_proto_domain_names.DnsIdentity)
    (encoding : fictionet_proto_domain_names.SanEncoding) (s : Slice U8) :
    fictionet_proto_domain_names.certificate_dns_name identity encoding s =
      ok (match identity, encoding with
        | .Host, .DnsName => isHostName s.val
        | _, _ => false) := by
  cases identity <;> cases encoding <;>
    simp [fictionet_proto_domain_names.certificate_dns_name, host_name_effect]

end DomainNamesProofs.Effect
