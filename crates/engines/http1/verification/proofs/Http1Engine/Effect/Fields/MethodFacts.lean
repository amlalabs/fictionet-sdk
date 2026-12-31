import Http1Engine.Effect.Fields.Exact
import Http1Connection

/-! # Effect lemma for `rules.method_facts` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1 Http1Spec
open Http1Spec.Ref
open Http1ChunkLine (specBytes)

namespace Http1EngineRuns

set_option autoImplicit false

theorem sb_eq_iff (m : Slice U8) (l : List U8) : (m.val = l) ↔ Http1Bridge.sb m = specBytes l :=
  ⟨fun h => by rw [Http1Bridge.sb, h], fun h => Http1Bridge.specBytes_inj h⟩

theorem str_GET : str "GET" = specBytes [71#u8, 69#u8, 84#u8] := by decide
theorem str_OPTIONS : str "OPTIONS" = specBytes [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8] := by
  decide
theorem str_TRACE : str "TRACE" = specBytes [84#u8, 82#u8, 65#u8, 67#u8, 69#u8] := by decide
theorem str_PUT : str "PUT" = specBytes [80#u8, 85#u8, 84#u8] := by decide
theorem str_DELETE : str "DELETE" = specBytes [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8] := by
  decide

/-- Postcondition of `rules.method_facts`. -/
structure MethodFactsPost (m : Slice U8) where
  asked : fictionet_proto_http1.http1.head.Asked
  safe : Bool
  idem : Bool
  eq : rules.method_facts m = ok (asked, safe, idem)
  asked_eq : asked = (if Http1Bridge.sb m = str "HEAD" then .Head
    else if Http1Bridge.sb m = str "CONNECT" then .Connect else .Other)
  safe_eq : safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m)
  idem_eq : idem = idempotentMethodKnown (fun _ => false) (Http1Bridge.sb m)

/-- `method_facts`: the method's kind for framing (`asked`), whether it is
safe (RFC 9110 9.2.1), and whether it is idempotent (RFC 9110 9.2.2). -/
def method_facts_spec (m : Slice U8) : MethodFactsPost m := by
  let asked := if Http1Bridge.sb m = str "HEAD" then fictionet_proto_http1.http1.head.Asked.Head
    else if Http1Bridge.sb m = str "CONNECT" then .Connect else .Other
  let safe := decide (m.val = [71#u8, 69#u8, 84#u8]) ||
      decide (m.val = [72#u8, 69#u8, 65#u8, 68#u8]) ||
      decide (m.val = [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8]) ||
      decide (m.val = [84#u8, 82#u8, 65#u8, 67#u8, 69#u8])
  let idem := safe || decide (m.val = [80#u8, 85#u8, 84#u8]) ||
      decide (m.val = [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8])
  have hsafe_eq : safe = safeMethodKnown (fun _ => false) (Http1Bridge.sb m) := by
    dsimp only [safe]
    have eG := sb_eq_iff m [71#u8, 69#u8, 84#u8]
    have eH := sb_eq_iff m [72#u8, 69#u8, 65#u8, 68#u8]
    have eO := sb_eq_iff m [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8]
    have eT := sb_eq_iff m [84#u8, 82#u8, 65#u8, 67#u8, 69#u8]
    rw [← str_GET] at eG; rw [← Http1Bridge.Head.str_HEAD] at eH
    rw [← str_OPTIONS] at eO; rw [← str_TRACE] at eT
    unfold safeMethodKnown
    by_cases hG : Http1Bridge.sb m = str "GET"
    · simp [eG.mpr hG, hG]
    by_cases hH : Http1Bridge.sb m = str "HEAD"
    · simp [eH.mpr hH, hH]
    by_cases hO : Http1Bridge.sb m = str "OPTIONS"
    · simp [eO.mpr hO, hO]
    by_cases hT : Http1Bridge.sb m = str "TRACE"
    · simp [eT.mpr hT, hT]
    have nG : ¬ m.val = [71#u8, 69#u8, 84#u8] := fun h => hG (eG.mp h)
    have nH : ¬ m.val = [72#u8, 69#u8, 65#u8, 68#u8] := fun h => hH (eH.mp h)
    have nO : ¬ m.val = [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8] := fun h => hO (eO.mp h)
    have nT : ¬ m.val = [84#u8, 82#u8, 65#u8, 67#u8, 69#u8] := fun h => hT (eT.mp h)
    simp [nG, nH, nO, nT, hG, hH, hO, hT]
  have hidem_eq : idem = idempotentMethodKnown (fun _ => false) (Http1Bridge.sb m) := by
    dsimp only [idem]; rw [hsafe_eq]
    have eP := sb_eq_iff m [80#u8, 85#u8, 84#u8]
    have eD := sb_eq_iff m [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8]
    rw [← str_PUT] at eP; rw [← str_DELETE] at eD
    unfold idempotentMethodKnown
    by_cases hS : safeMethodKnown (fun _ => false) (Http1Bridge.sb m) = true
    · simp [hS]
    · simp only [Bool.not_eq_true] at hS
      by_cases hP : Http1Bridge.sb m = str "PUT"
      · simp [eP.mpr hP, hP]
      · by_cases hD : Http1Bridge.sb m = str "DELETE"
        · simp [eD.mpr hD, hD]
        · have nP : ¬ m.val = [80#u8, 85#u8, 84#u8] := fun h => hP (eP.mp h)
          have nD : ¬ m.val = [68#u8, 69#u8, 76#u8, 69#u8, 84#u8, 69#u8] := fun h => hD (eD.mp h)
          simp [hS, nP, nD, hP, hD]
  exact {
    asked := asked
    safe := safe
    idem := idem
    eq := by
      unfold rules.method_facts
      simp only [Http1Bridge.Head.asked_spec, exact_spec, lift, bind_ok, Std.Array.val_to_slice,
        Std.Array.make_val, asked, safe, idem]
    asked_eq := rfl
    safe_eq := hsafe_eq
    idem_eq := hidem_eq
  }

/-- Equation form of `rules.method_facts`. -/
theorem method_facts_eq (m : Slice U8) :
    rules.method_facts m =
      ok ((method_facts_spec m).asked, (method_facts_spec m).safe, (method_facts_spec m).idem) :=
  (method_facts_spec m).eq

theorem method_facts_asked {m : Slice U8} {asked safe idem}
    (run : rules.method_facts m = ok (asked, safe, idem)) :
    fictionet_proto_http1.http1.head.asked m = ok asked := by
  rw [method_facts_eq] at run
  cases Result.ok_injective run
  rw [Http1Bridge.Head.asked_spec, (method_facts_spec m).asked_eq]

/-- Owning-crate alias for `Version.at_least_11`. -/
theorem at_least_11_spec (v : fictionet_proto_http1.http1.start.Version) :
    fictionet_proto_http1.http1.start.Version.at_least_11 v =
      ok (Http1Bridge.Head.specVersion v).atLeast11 :=
  Http1Bridge.Head.at_least_11_eq v

theorem http_11_is_modern :
    fictionet_proto_http1.http1.start.Version.at_least_11 .HTTP_11 = ok true := by
  simp [fictionet_proto_http1.http1.start.Version.at_least_11,
    fictionet_proto_http1.http1.start.Version.HTTP_11]

end Http1EngineRuns
