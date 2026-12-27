module
public import Http1Engine.Effect.Http1.Active
public import Http1Engine.Effect.Http1.Send
public import Http1Engine.Effect.Http1.FinishSending
import all FictionetEngineHttp1.Groups.rules_Http1_send_data
@[expose] public section

/-! # Effect lemma for `rules.Http1.send_data` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section SendDataEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Suffix-send step inside `rules.Http1.send_data`. -/
def sendDataSuffix (s2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (wire_oct : Usize)
    (room_back1 : Slice U8 → fictionet_core.byte_stream.octets.Short) (s3_sl : Slice U8) :
    core.result.Result Usize fictionet_proto_http1.http1.encoder.Refused →
    Result (Http1 B H K C HEAD LINES PENDING USER WIRE)
  | .Ok suffix =>
    if suffix != 0#usize then do
      let after1 ← fictionet_core.byte_stream.octets.Short.keep (room_back1 s3_sl) suffix
      rules.Http1.send aR aM cB hH kK cC { s2 with encoder := e1, wire_octets := wire_oct }
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short after1) false)
    else ok { s2 with encoder := e1, wire_octets := wire_oct }
  | .Err _ => ok { s2 with encoder := e1, wire_octets := wire_oct }

/-- Shared chunk-send sequence inside `rules.Http1.send_data` once `Encoder.content` returns `Ok`. -/
structure SendDataSent (s s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) (length : Usize)
    (before : fictionet_core.byte_stream.octets.Short) where
  s0 : Slice U8
  room_back : Slice U8 → fictionet_core.byte_stream.octets.Short
  hroom0 : fictionet_core.byte_stream.octets.Short.room before = ok (s0, room_back)
  pref : Usize
  e : fictionet_proto_http1.http1.encoder.Encoder K LINES
  s0' : Slice U8
  hcont : fictionet_proto_http1.http1.encoder.Encoder.content kK s.encoder length s0 =
    ok (.Ok pref, e, s0')
  s1 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hs1 : (if pref != 0#usize then do
      let before2 ← fictionet_core.byte_stream.octets.Short.keep (room_back s0') pref
      rules.Http1.send aR aM cB hH kK cC { s with encoder := e }
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short before2) false)
    else ok { s with encoder := e }) = ok s1
  s2 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hs2 : rules.Http1.send aR aM cB hH kK cC s1 (Wire.Octets bytes true) = ok s2
  wire_oct : Usize
  hwire : s2.wire_octets + length = ok wire_oct
  s2_sl : Slice U8
  room_back1 : Slice U8 → fictionet_core.byte_stream.octets.Short
  hroom1 : fictionet_core.byte_stream.octets.Short.room before = ok (s2_sl, room_back1)
  r1 : core.result.Result Usize fictionet_proto_http1.http1.encoder.Refused
  e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES
  s3_sl : Slice U8
  hce : fictionet_proto_http1.http1.encoder.Encoder.content_end kK s2.encoder s2_sl = ok (r1, e1, s3_sl)
  s3 : Http1 B H K C HEAD LINES PENDING USER WIRE
  hs3 : sendDataSuffix aR aM cB hH kK cC s2 e1 wire_oct room_back1 s3_sl r1 = ok s3
  hact : rules.Http1.active aR aM cB hH kK cC s3 = ok s4

/-- Exact branch relation for `rules.Http1.send_data`. -/
inductive SendDataRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notBody
      (hw : s.write = .Ready ∨ s.write = .Ended)
      (hres : res = (false, s))
  | disallowed
      (w : Sending) (length : Usize)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hdis : w.content_allowed = false)
      (hres : res = (false, s))
  | zeroLen
      (w : Sending)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok 0#usize)
      (hallow : w.content_allowed = true)
      (hres : res = (false, s))
  | overPiece
      (w : Sending) (length : Usize)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hgt : length > s.config.piece)
      (hres : res = (false, s))
  | overLeft
      (w : Sending) (length : Usize) (left len64 : U64)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = some left)
      (hcast : lift (UScalar.cast .U64 length) = ok len64)
      (hgt : len64 > left)
      (hres : res = (false, s))
  | noneContentErr
      (w : Sending) (length : Usize) (before : fictionet_core.byte_stream.octets.Short)
      (s0 s0' : Slice U8) (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = none)
      (hbef : fictionet_core.byte_stream.octets.Short.new = ok before)
      (hroom : fictionet_core.byte_stream.octets.Short.room before = ok (s0, room_back))
      (hcont : fictionet_proto_http1.http1.encoder.Encoder.content kK s.encoder length s0 =
        ok (.Err err, e, s0'))
      (hres : res = (false, { s with encoder := e }))
  | noneSent
      (w : Sending) (length : Usize) (before : fictionet_core.byte_stream.octets.Short)
      (s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = none)
      (hbef : fictionet_core.byte_stream.octets.Short.new = ok before)
      (hsent : SendDataSent aR aM cB hH kK cC s s4 bytes length before)
      (hres : res = (true, { s4 with write := .Body { w with waiting := none, sent := true } }))
  | someContentErr
      (w : Sending) (length : Usize) (left len64 rem : U64)
      (before : fictionet_core.byte_stream.octets.Short)
      (s0 s0' : Slice U8) (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = some left)
      (hcast : lift (UScalar.cast .U64 length) = ok len64)
      (hle_l : ¬ (len64 > left))
      (hsub : left - len64 = ok rem)
      (hbef : fictionet_core.byte_stream.octets.Short.new = ok before)
      (hroom : fictionet_core.byte_stream.octets.Short.room before = ok (s0, room_back))
      (hcont : fictionet_proto_http1.http1.encoder.Encoder.content kK s.encoder length s0 =
        ok (.Err err, e, s0'))
      (hres : res = (false, { s with encoder := e }))
  | someFinish
      (w : Sending) (length : Usize) (left len64 : U64)
      (before : fictionet_core.byte_stream.octets.Short)
      (s4 s5 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (s4_sl s5_sl : Slice U8) (rb2 : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (r2 : core.result.Result Usize fictionet_proto_http1.http1.encoder.Refused)
      (e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES) (finished : Bool)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = some left)
      (hcast : lift (UScalar.cast .U64 length) = ok len64)
      (hle_l : ¬ (len64 > left))
      (hsub : left - len64 = ok 0#u64)
      (hbef : fictionet_core.byte_stream.octets.Short.new = ok before)
      (hsent : SendDataSent aR aM cB hH kK cC s s4 bytes length before)
      (hroom2 : fictionet_core.byte_stream.octets.Short.room before = ok (s4_sl, rb2))
      (henc_fin : fictionet_proto_http1.http1.encoder.Encoder.finish kK s4.encoder s4_sl =
        ok (r2, e2, s5_sl))
      (his_ok : core.result.Result.is_ok r2 = ok finished)
      (hfin : rules.Http1.finish_sending aR aM cB hH kK cC
        { s4 with encoder := e2,
                  write := .Body { w with left := some 0#u64, waiting := none, sent := true },
                  overrun := s4.overrun || !finished }
        { w with left := some 0#u64, waiting := none, sent := true } = ok s5)
      (hres : res = (true, s5))
  | someKeep
      (w : Sending) (length : Usize) (left len64 rem : U64)
      (before : fictionet_core.byte_stream.octets.Short)
      (s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hw : s.write = .Body w)
      (hlen : fictionet_core.byte_stream.octets.Octets.len aR bytes = ok length)
      (hallow : w.content_allowed = true)
      (hne : length ≠ 0#usize)
      (hle : ¬ (length > s.config.piece))
      (hleft : w.left = some left)
      (hcast : lift (UScalar.cast .U64 length) = ok len64)
      (hle_l : ¬ (len64 > left))
      (hsub : left - len64 = ok rem)
      (hrem_ne : rem ≠ 0#u64)
      (hbef : fictionet_core.byte_stream.octets.Short.new = ok before)
      (hsent : SendDataSent aR aM cB hH kK cC s s4 bytes length before)
      (hres : res = (true, { s4 with write := .Body { w with left := some rem, waiting := none, sent := true } }))

/-- Exact two-way effect lemma for `rules.Http1.send_data`. -/
theorem send_data_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B)
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.send_data aR aM cB hH kK cC s bytes = ok res ↔
    SendDataRun aR aM cB hH kK cC s bytes res := by
  constructor
  · intro h
    unfold rules.Http1.send_data at h
    cases hw : s.write with
    | Ready => rw [hw] at h; ok_simp h; exact .notBody (Or.inl hw) h.symm
    | Ended => rw [hw] at h; ok_simp h; exact .notBody (Or.inr hw) h.symm
    | Body w =>
      rw [hw] at h; ok_simp h
      obtain ⟨length, hlen, h⟩ := h
      cases hallow : w.content_allowed with
      | false =>
        rw [hallow] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
        exact .disallowed w length hw hlen hallow h.symm
      | true =>
        rw [hallow] at h; simp only [↓reduceIte] at h
        by_cases hzero : length = 0#usize
        · rw [ite_eq_left hzero] at h; ok_simp h; subst hzero
          exact .zeroLen w hw hlen hallow h.symm
        · rw [ite_eq_right hzero] at h
          by_cases hgt : length > s.config.piece
          · rw [ite_eq_left hgt] at h; ok_simp h
            exact .overPiece w length hw hlen hallow hzero hgt h.symm
          · rw [ite_eq_right hgt] at h
            cases hleft : w.left with
            | none =>
              rw [hleft] at h; ok_simp h
              obtain ⟨before, hbef, h⟩ := h
              obtain ⟨s0, h⟩ := h
              obtain ⟨rb0, hroom0, h⟩ := h
              obtain ⟨r, h⟩ := h
              obtain ⟨e, h⟩ := h
              obtain ⟨s0', hcont, h⟩ := h
              cases r with
              | Err err =>
                ok_simp h; rw [← hw] at h
                exact .noneContentErr w length before s0 s0' rb0 err e hw hlen hallow hzero hgt
                  hleft hbef hroom0 hcont h.symm
              | Ok pref =>
                ok_simp h
                obtain ⟨s1, hs1, h⟩ := h
                obtain ⟨s2, hs2, h⟩ := h
                obtain ⟨wire_oct, hwire, h⟩ := h
                obtain ⟨s2_sl, h⟩ := h
                obtain ⟨rb1, hroom1, h⟩ := h
                obtain ⟨r1, h⟩ := h
                obtain ⟨e1, h⟩ := h
                obtain ⟨s3_sl, hce, h⟩ := h
                obtain ⟨s3, hs3, h⟩ := h
                obtain ⟨s4, hact, h⟩ := h
                rw [← hw] at hs1
                have hw_eq : { w with left := none, waiting := none, content_allowed := true, sent := true } =
                    { w with waiting := none, sent := true } := by rw [← hleft, ← hallow]
                rw [hw_eq] at h
                have hs3' : sendDataSuffix aR aM cB hH kK cC s2 e1 wire_oct rb1 s3_sl r1 = ok s3 := by
                  cases r1 <;> exact hs3
                exact .noneSent w length before s4 hw hlen hallow hzero hgt hleft hbef
                  { s0 := s0, room_back := rb0, hroom0 := hroom0, pref := pref, e := e, s0' := s0',
                    hcont := hcont, s1 := s1, hs1 := hs1, s2 := s2, hs2 := hs2,
                    wire_oct := wire_oct, hwire := hwire, s2_sl := s2_sl, room_back1 := rb1,
                    hroom1 := hroom1, r1 := r1, e1 := e1, s3_sl := s3_sl, hce := hce,
                    s3 := s3, hs3 := hs3', hact := hact } h.symm
            | some left =>
              rw [hleft] at h; ok_simp h
              obtain ⟨len64, hcast, h⟩ := h
              by_cases hgtl : len64 > left
              · rw [ite_eq_left hgtl] at h; ok_simp h
                exact .overLeft w length left len64 hw hlen hallow hzero hgt hleft hcast hgtl h.symm
              · rw [ite_eq_right hgtl] at h; ok_simp h
                obtain ⟨len64', hcast', h⟩ := h
                have hce : len64' = len64 := by rw [hcast, ok_eq_ok] at hcast'; exact hcast'.symm
                rw [hce] at h
                obtain ⟨rem, hsub, h⟩ := h
                obtain ⟨before, hbef, h⟩ := h
                obtain ⟨s0, h⟩ := h
                obtain ⟨rb0, hroom0, h⟩ := h
                obtain ⟨r, h⟩ := h
                obtain ⟨e, h⟩ := h
                obtain ⟨s0', hcont, h⟩ := h
                cases r with
                | Err err =>
                  ok_simp h; rw [← hw] at h
                  exact .someContentErr w length left len64 rem before s0 s0' rb0 err e hw hlen
                    hallow hzero hgt hleft hcast hgtl hsub hbef hroom0 hcont h.symm
                | Ok pref =>
                  ok_simp h
                  obtain ⟨s1, hs1, h⟩ := h
                  obtain ⟨s2, hs2, h⟩ := h
                  obtain ⟨wire_oct, hwire, h⟩ := h
                  obtain ⟨s2_sl, h⟩ := h
                  obtain ⟨rb1, hroom1, h⟩ := h
                  obtain ⟨r1, h⟩ := h
                  obtain ⟨e1, h⟩ := h
                  obtain ⟨s3_sl, hce, h⟩ := h
                  obtain ⟨s3, hs3, h⟩ := h
                  obtain ⟨s4, hact, h⟩ := h
                  obtain ⟨b0, hb0, h⟩ := h
                  rw [← hw] at hs1
                  have hs3' : sendDataSuffix aR aM cB hH kK cC s2 e1 wire_oct rb1 s3_sl r1 = ok s3 := by
                    cases r1 <;> exact hs3
                  have hsent : SendDataSent aR aM cB hH kK cC s s4 bytes length before :=
                    { s0 := s0, room_back := rb0, hroom0 := hroom0, pref := pref, e := e, s0' := s0',
                      hcont := hcont, s1 := s1, hs1 := hs1, s2 := s2, hs2 := hs2,
                      wire_oct := wire_oct, hwire := hwire, s2_sl := s2_sl, room_back1 := rb1,
                      hroom1 := hroom1, r1 := r1, e1 := e1, s3_sl := s3_sl, hce := hce,
                      s3 := s3, hs3 := hs3', hact := hact }
                  cases b0 with
                  | true =>
                    have hrem0 : rem = 0#u64 := by
                      split at hb0
                      · rfl
                      · simp only [ok_eq_ok, Bool.false_eq_true] at hb0
                    subst hrem0
                    simp only [↓reduceIte] at h; ok_simp h
                    obtain ⟨s4_sl, h⟩ := h
                    obtain ⟨rb2, hroom2, h⟩ := h
                    obtain ⟨r2, h⟩ := h
                    obtain ⟨e2, h⟩ := h
                    obtain ⟨s5_sl, henc_fin, h⟩ := h
                    obtain ⟨finished, his_ok, h⟩ := h
                    obtain ⟨s5, hfin, h⟩ := h
                    have hw_eq : { w with left := some 0#u64, waiting := none, content_allowed := true, sent := true } =
                        { w with left := some 0#u64, waiting := none, sent := true } := by simp only [hallow]
                    have hdec : decide (¬finished = true) = !finished := by cases finished <;> rfl
                    rw [hw_eq, hdec] at hfin
                    exact .someFinish w length left len64 before s4 s5 s4_sl s5_sl rb2 r2 e2 finished
                      hw hlen hallow hzero hgt hleft hcast hgtl hsub hbef hsent hroom2 henc_fin
                      his_ok hfin h.symm
                  | false =>
                    have hrem_ne : rem ≠ 0#u64 := by
                      intro hz; subst hz
                      split at hb0
                      · simp only [ok_eq_ok, Bool.true_eq_false] at hb0
                      · rename_i hne; exact hne rfl
                    simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
                    have hw_eq : { w with left := some rem, waiting := none, content_allowed := true, sent := true } =
                        { w with left := some rem, waiting := none, sent := true } := by simp only [hallow]
                    rw [hw_eq] at h
                    exact .someKeep w length left len64 rem before s4 hw hlen hallow hzero hgt
                      hleft hcast hgtl hsub hrem_ne hbef hsent h.symm
  · intro h
    unfold rules.Http1.send_data
    cases h with
    | notBody hw hres => rcases hw with hw | hw <;> simp [hw, hres]
    | disallowed w length hw hlen hdis hres =>
      rw [hw]; dsimp only; rw [hlen]; simp [hdis, hres]
    | zeroLen w hw hlen hallow hres =>
      rw [hw]; dsimp only; rw [hlen]; simp [hallow, hres]
    | overPiece w length hw hlen hallow hne hgt hres =>
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_left hgt, hres]
    | overLeft w length left len64 hw hlen hallow hne hle hleft hcast hgt hres =>
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hcast]; simp only [bind_ok, ite_eq_left hgt, hres]
    | noneContentErr w length before s0 s0' rb0 err e hw hlen hallow hne hle hleft hbef hroom hcont hres =>
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hbef]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, uncurry_apply_pair]
      rw [hcont]; simp only [bind_ok, uncurry_apply_pair]; rw [← hw, hres]
    | noneSent w length before s4 hw hlen hallow hne hle hleft hbef hsent hres =>
      have hrm1 := hsent.hroom0.symm.trans hsent.hroom1
      simp only [ok_eq_ok, Prod.mk.injEq] at hrm1
      have hw_eq : { w with left := none, waiting := none, content_allowed := true, sent := true } =
          { w with waiting := none, sent := true } := by rw [← hleft, ← hallow]
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hbef]; simp only [bind_ok]; rw [hsent.hroom0]; simp only [bind_ok, uncurry_apply_pair]
      rw [hsent.hcont]; simp only [bind_ok, uncurry_apply_pair]; rw [← hw, hsent.hs1]; simp only [bind_ok]
      rw [hsent.hs2]; simp only [bind_ok]; rw [hsent.hwire]; simp only [bind_ok]
      rw [hrm1.1, hrm1.2, hsent.hce]; simp only [bind_ok, uncurry_apply_pair]
      cases hr1 : hsent.r1 <;> (
        have hs3 := hsent.hs3; rw [hr1, sendDataSuffix] at hs3
        dsimp only; rw [hs3]; simp only [bind_ok]; rw [hsent.hact]; simp only [bind_ok, hw_eq, hres])
    | someContentErr w length left len64 rem before s0 s0' rb0 err e hw hlen hallow hne hle hleft
        hcast hle_l hsub hbef hroom hcont hres =>
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hcast]; simp only [bind_ok, ite_eq_right hle_l]
      rw [hsub]; simp only [bind_ok]; rw [hbef]; simp only [bind_ok]
      rw [hroom]; simp only [bind_ok, uncurry_apply_pair]; rw [hcont]; simp only [bind_ok, uncurry_apply_pair]
      rw [← hw, hres]
    | someFinish w length left len64 before s4 s5 s4_sl s5_sl rb2 r2 e2 finished hw hlen hallow
        hne hle hleft hcast hle_l hsub hbef hsent hroom2 henc_fin his_ok hfin hres =>
      have hrm1 := hsent.hroom0.symm.trans hsent.hroom1
      have hrm2 := hsent.hroom0.symm.trans hroom2
      simp only [ok_eq_ok, Prod.mk.injEq] at hrm1 hrm2
      have hw_eq : { w with left := some 0#u64, waiting := none, content_allowed := true, sent := true } =
          { w with left := some 0#u64, waiting := none, sent := true } := by simp only [hallow]
      have hdec : decide (¬finished = true) = !finished := by cases finished <;> rfl
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hcast]; simp only [bind_ok, ite_eq_right hle_l]
      rw [hsub]; simp only [bind_ok]; rw [hbef]; simp only [bind_ok]
      rw [hsent.hroom0]; simp only [bind_ok, uncurry_apply_pair]; rw [hsent.hcont]; simp only [bind_ok, uncurry_apply_pair]
      rw [← hw, hsent.hs1]; simp only [bind_ok]; rw [hsent.hs2]; simp only [bind_ok]
      rw [hsent.hwire]; simp only [bind_ok]
      rw [hrm1.1, hrm1.2, hsent.hce]; simp only [bind_ok, uncurry_apply_pair]
      cases hr1 : hsent.r1 <;> (
        have hs3 := hsent.hs3; rw [hr1, sendDataSuffix] at hs3
        dsimp only; rw [hs3]; simp only [bind_ok]; rw [hsent.hact]; simp only [bind_ok]
        split
        · simp only [bind_ok, ↓reduceIte]
          rw [← hrm1.1, hrm2.1, henc_fin]; simp only [bind_ok, uncurry_apply_pair]
          rw [his_ok]; simp only [bind_ok, hw_eq, hdec]; rw [hfin]; simp [hres]
        · rename_i hne; exact (hne rfl).elim)
    | someKeep w length left len64 rem before s4 hw hlen hallow hne hle hleft hcast hle_l hsub
        hrem_ne hbef hsent hres =>
      have hrm1 := hsent.hroom0.symm.trans hsent.hroom1
      simp only [ok_eq_ok, Prod.mk.injEq] at hrm1
      have hw_eq : { w with left := some rem, waiting := none, content_allowed := true, sent := true } =
          { w with left := some rem, waiting := none, sent := true } := by simp only [hallow]
      rw [hw]; dsimp only; rw [hlen]
      simp only [bind_ok, hallow, ↓reduceIte, ite_eq_right hne, ite_eq_right hle, hleft]
      rw [hcast]; simp only [bind_ok, ite_eq_right hle_l]
      rw [hsub]; simp only [bind_ok]; rw [hbef]; simp only [bind_ok]
      rw [hsent.hroom0]; simp only [bind_ok, uncurry_apply_pair]; rw [hsent.hcont]; simp only [bind_ok, uncurry_apply_pair]
      rw [← hw, hsent.hs1]; simp only [bind_ok]; rw [hsent.hs2]; simp only [bind_ok]
      rw [hsent.hwire]; simp only [bind_ok]
      rw [hrm1.1, hrm1.2, hsent.hce]; simp only [bind_ok, uncurry_apply_pair]
      cases hr1 : hsent.r1 <;> (
        have hs3 := hsent.hs3; rw [hr1, sendDataSuffix] at hs3
        dsimp only; rw [hs3]; simp only [bind_ok]; rw [hsent.hact]; simp only [bind_ok]
        split
        · exfalso; exact hrem_ne rfl
        · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hw_eq, hres])

/-- Non-finishing `send_data` branch staying in `Write.Body`. -/
structure SendDataKeep (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) : Prop where
  base : FinishSendingBase s s'
  rules : s'.rules = s.rules
  read : s'.read = s.read
  connection : s'.connection = s.connection
  exchanges : s'.exchanges = s.exchanges
  oldest : s'.oldest = s.oldest
  user : s'.user = s.user
  handoff : s'.pending_handoff = s.pending_handoff
  write_body : ∃ w', s'.write = .Body w' ∧ w'.close = w.close

/-- Intermediate state of `send_data` before calling `finish_sending`. -/
structure SendDataFinishMid (s s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) : Prop where
  server : s1.server = s.server
  config : s1.config = s.config
  rules : s1.rules = s.rules
  read : s1.read = s.read
  write : s1.write = .Body { w with left := some 0#u64, waiting := none, sent := true }
  connection : s1.connection = s.connection
  decoder : s1.decoder = s.decoder
  reading : s1.reading = s.reading
  segment : s1.segment = s.segment
  carry : s1.carry = s.carry
  below : s1.below = s.below
  exchanges : s1.exchanges = s.exchanges
  oldest : s1.oldest = s.oldest
  user : s1.user = s.user
  handoff : s1.pending_handoff = s.pending_handoff

/-- Postcondition of `rules.Http1.send_data`. -/
inductive SendDataOutcome (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (p : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | idle (hf : p.1 = false) (core : SameCore s p.2) (user : p.2.user = s.user)
  | keep (ht : p.1 = true) (w : Sending) (hw : s.write = .Body w)
      (h : SendDataKeep s p.2 w)
  | finish (ht : p.1 = true) (w : Sending) (hw : s.write = .Body w)
      (base : FinishSendingBase s p.2)
      (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hfin : rules.Http1.finish_sending aR aM cB hH kK cC s1
        { w with left := some 0#u64, waiting := none, sent := true } = ok p.2)
      (mid : SendDataFinishMid s s1 w)

private theorem send_data_sent_core (s s4 : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) (length : Usize)
    (before : fictionet_core.byte_stream.octets.Short)
    (hsent : SendDataSent aR aM cB hH kK cC s s4 bytes length before) :
    SameCore s s4 ∧ s4.user = s.user := by
  have sc1 : SameCore s hsent.s1 ∧ hsent.s1.user = s.user := by
    have h1 := hsent.hs1
    split at h1
    · ok_simp h1; obtain ⟨_, -, h1⟩ := h1
      obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := hsent.e } _ hsent.s1 h1
      exact ⟨{ server := sc.server, config := sc.config, rules := sc.rules,
               read := sc.read, write := sc.write, connection := sc.connection,
               decoder := sc.decoder, reading := sc.reading, segment := sc.segment,
               carry := sc.carry, below := sc.below, exchanges := sc.exchanges,
               oldest := sc.oldest, handoff := sc.handoff }, hu⟩
    · ok_simp h1; rw [← h1]; exact ⟨SameCore.of_rfl, rfl⟩
  have sc2 := send_core aR aM cB hH kK cC hsent.s1 _ hsent.s2 hsent.hs2
  have sc3 : SameCore hsent.s2 hsent.s3 ∧ hsent.s3.user = hsent.s2.user := by
    have h3 := hsent.hs3
    cases hr1 : hsent.r1 with
    | Ok suf =>
      rw [hr1, sendDataSuffix] at h3
      split at h3
      · ok_simp h3; obtain ⟨_, -, h3⟩ := h3
        obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC
          { hsent.s2 with encoder := hsent.e1, wire_octets := hsent.wire_oct } _ hsent.s3 h3
        exact ⟨{ server := sc.server, config := sc.config, rules := sc.rules,
                 read := sc.read, write := sc.write, connection := sc.connection,
                 decoder := sc.decoder, reading := sc.reading, segment := sc.segment,
                 carry := sc.carry, below := sc.below, exchanges := sc.exchanges,
                 oldest := sc.oldest, handoff := sc.handoff }, hu⟩
      · ok_simp h3; rw [← h3]; exact ⟨SameCore.of_rfl, rfl⟩
    | Err _ =>
      rw [hr1, sendDataSuffix] at h3; ok_simp h3; rw [← h3]; exact ⟨SameCore.of_rfl, rfl⟩
  have sc4 := active_core aR aM cB hH kK cC hsent.s3 s4 hsent.hact
  exact ⟨sc1.1.trans (sc2.1.trans (sc3.1.trans sc4.1)),
         sc4.2.trans (sc3.2.trans (sc2.2.trans sc1.2))⟩

theorem send_data_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (bytes : fictionet_core.byte_stream.octets.Octets B) :
    Ok (rules.Http1.send_data aR aM cB hH kK cC s bytes) fun p =>
      SendDataOutcome aR aM cB hH kK cC s p := by
  intro p h
  cases (send_data_iff aR aM cB hH kK cC s bytes p).mp h with
  | notBody _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | disallowed _ _ _ _ _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | zeroLen _ _ _ _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | overPiece _ _ _ _ _ _ _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | overLeft _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | noneContentErr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | someContentErr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres =>
    rw [hres]; exact .idle rfl SameCore.of_rfl rfl
  | noneSent w length before s4 hw _ _ _ _ _ _ hsent hres =>
    have sc14 := send_data_sent_core aR aM cB hH kK cC s s4 bytes length before hsent
    rw [hres]
    exact .keep rfl w hw {
      base := { server := sc14.1.server, config := sc14.1.config, decoder := sc14.1.decoder,
                reading := sc14.1.reading, segment := sc14.1.segment, carry := sc14.1.carry,
                below := sc14.1.below }
      rules := sc14.1.rules, read := sc14.1.read, connection := sc14.1.connection,
      exchanges := sc14.1.exchanges, oldest := sc14.1.oldest, user := sc14.2,
      handoff := sc14.1.handoff, write_body := ⟨_, rfl, rfl⟩
    }
  | someKeep w length _ _ _ before s4 hw _ _ _ _ _ _ _ _ _ _ hsent hres =>
    have sc14 := send_data_sent_core aR aM cB hH kK cC s s4 bytes length before hsent
    rw [hres]
    exact .keep rfl w hw {
      base := { server := sc14.1.server, config := sc14.1.config, decoder := sc14.1.decoder,
                reading := sc14.1.reading, segment := sc14.1.segment, carry := sc14.1.carry,
                below := sc14.1.below }
      rules := sc14.1.rules, read := sc14.1.read, connection := sc14.1.connection,
      exchanges := sc14.1.exchanges, oldest := sc14.1.oldest, user := sc14.2,
      handoff := sc14.1.handoff, write_body := ⟨_, rfl, rfl⟩
    }
  | someFinish w length _ _ before s4 s5 _ _ _ _ _ _ hw _ _ _ _ _ _ _ _ _ hsent _ _ _ hfin hres =>
    have sc14 := send_data_sent_core aR aM cB hH kK cC s s4 bytes length before hsent
    obtain ⟨_, hfc⟩ := finish_sending_core aR aM cB hH kK cC _ _ s5 hfin
    rw [hres]
    exact .finish rfl w hw
      { server := hfc.base.server.trans sc14.1.server,
        config := hfc.base.config.trans sc14.1.config,
        decoder := hfc.base.decoder.trans sc14.1.decoder,
        reading := hfc.base.reading.trans sc14.1.reading,
        segment := hfc.base.segment.trans sc14.1.segment,
        carry := hfc.base.carry.trans sc14.1.carry,
        below := hfc.base.below.trans sc14.1.below }
      _ hfin
      { server := sc14.1.server, config := sc14.1.config, rules := sc14.1.rules,
        read := sc14.1.read, write := rfl, connection := sc14.1.connection,
        decoder := sc14.1.decoder, reading := sc14.1.reading,
        segment := sc14.1.segment, carry := sc14.1.carry, below := sc14.1.below,
        exchanges := sc14.1.exchanges, oldest := sc14.1.oldest,
        user := sc14.2, handoff := sc14.1.handoff }

end SendDataEffect

end Http1EngineRuns
