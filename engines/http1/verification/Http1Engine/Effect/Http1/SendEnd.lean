module
public import Http1Engine.Effect.Http1.Send
public import Http1Engine.Effect.Http1.FinishSending
import all FictionetEngineHttp1.Groups.rules_Http1_send_end
@[expose] public section

/-! # Effect lemma for `rules.Http1.send_end` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineLengthBody (ok_eq_ok Ok)

namespace Http1EngineRuns

set_option autoImplicit false

section SendEndEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

private theorem send_end_guard_eq {α : Type} (srv expects sent : Bool) (go nope : α) :
    (if srv = true then go
     else if expects = true then if sent = true then go else nope
     else go) =
    (if (srv || !expects || sent) = true then go else nope) := by
  cases srv <;> cases expects <;> cases sent <;> rfl

/-- Exact branch relation for `rules.Http1.send_end` once the body guards pass. -/
inductive SendEndTail (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) (trailers : Option (H × B))
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | noneErr
      (htr : trailers = none)
      (endBuf : fictionet_core.byte_stream.octets.Short)
      (s0 s1 : Slice U8) (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hnew : fictionet_core.byte_stream.octets.Short.new = ok endBuf)
      (hroom : fictionet_core.byte_stream.octets.Short.room endBuf = ok (s0, room_back))
      (hfin : fictionet_proto_http1.http1.encoder.Encoder.finish kK s.encoder s0 =
        ok (.Err err, e, s1))
      (hres : res = (false, { s with encoder := e }))
  | noneOk
      (htr : trailers = none)
      (endBuf end2 : fictionet_core.byte_stream.octets.Short)
      (s0 s1 : Slice U8) (room_back : Slice U8 → fictionet_core.byte_stream.octets.Short)
      (length : Usize) (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (st1 st2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hnew : fictionet_core.byte_stream.octets.Short.new = ok endBuf)
      (hroom : fictionet_core.byte_stream.octets.Short.room endBuf = ok (s0, room_back))
      (hfin : fictionet_proto_http1.http1.encoder.Encoder.finish kK s.encoder s0 =
        ok (.Ok length, e, s1))
      (hkeep : fictionet_core.byte_stream.octets.Short.keep (room_back s1) length = ok end2)
      (hsend : rules.Http1.send aR aM cB hH kK cC { s with encoder := e }
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short end2) false) = ok st1)
      (hfs : rules.Http1.finish_sending aR aM cB hH kK cC st1 w = ok st2)
      (hres : res = (true, st2))
  | someLastChunkErr
      (trailer : H) (room : B) (htr : trailers = some (trailer, room))
      (out out1 : Slice U8) (as_mut_back : Slice U8 → B)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (e : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hlc : fictionet_proto_http1.http1.encoder.Encoder.last_chunk kK s.encoder out =
        ok (.Err err, e, out1))
      (hres : res = (false, { s with encoder := e }))
  | someFieldsFalse
      (trailer : H) (room : B) (htr : trailers = some (trailer, room))
      (out out1 out2 : Slice U8) (as_mut_back : Slice U8 → B)
      (u : Unit) (e e1 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hlc : fictionet_proto_http1.http1.encoder.Encoder.last_chunk kK s.encoder out =
        ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 trailer = ok (false, e1, out2))
      (hres : res = (false, { s with encoder := e1 }))
  | someFinishErr
      (trailer : H) (room : B) (htr : trailers = some (trailer, room))
      (out out1 out2 out3 : Slice U8) (as_mut_back : Slice U8 → B)
      (u : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (err : fictionet_proto_http1.http1.encoder.Refused)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hlc : fictionet_proto_http1.http1.encoder.Encoder.last_chunk kK s.encoder out =
        ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 trailer = ok (true, e1, out2))
      (hfin : fictionet_proto_http1.http1.encoder.Encoder.finish kK e1 out2 =
        ok (.Err err, e2, out3))
      (hres : res = (false, { s with encoder := e2 }))
  | someOk
      (trailer : H) (room : B) (htr : trailers = some (trailer, room))
      (out out1 out2 out3 : Slice U8) (as_mut_back : Slice U8 → B)
      (u : Unit) (e e1 e2 : fictionet_proto_http1.http1.encoder.Encoder K LINES)
      (length : Usize) (range range1 : fictionet_core.piece.Piece B)
      (st1 st2 : Http1 B H K C HEAD LINES PENDING USER WIRE)
      (hmut : aM.as_mut room = ok (out, as_mut_back))
      (hlc : fictionet_proto_http1.http1.encoder.Encoder.last_chunk kK s.encoder out =
        ok (.Ok u, e, out1))
      (hwf : rules.write_fields hH kK e out1 trailer = ok (true, e1, out2))
      (hfin : fictionet_proto_http1.http1.encoder.Encoder.finish kK e1 out2 =
        ok (.Ok length, e2, out3))
      (hnew : fictionet_core.piece.Piece.new aR (as_mut_back out3) = ok range)
      (htrunc : fictionet_core.piece.Piece.truncate aR range length = ok range1)
      (hsend : rules.Http1.send aR aM cB hH kK cC { s with encoder := e2 }
        (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Range range1) false) = ok st1)
      (hfs : rules.Http1.finish_sending aR aM cB hH kK cC st1 w = ok st2)
      (hres : res = (true, st2))

/-- Exact branch relation for `rules.Http1.send_end`. -/
inductive SendEndRun (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B))
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  | notBody
      (hw : s.write = .Ready ∨ s.write = .Ended)
      (hres : res = (false, s))
  | blocked
      (w : Sending) (hw : s.write = .Body w)
      (hblk : (core.option.Option.is_some w.left || w.close.to_close) = true)
      (hres : res = (false, s))
  | expectsUnsent
      (w : Sending) (hw : s.write = .Body w)
      (hblk : (core.option.Option.is_some w.left || w.close.to_close) = false)
      (hguard : (s.server || !w.expects || w.sent) = false)
      (hres : res = (false, s))
  | run
      (w : Sending) (hw : s.write = .Body w)
      (hblk : (core.option.Option.is_some w.left || w.close.to_close) = false)
      (hguard : (s.server || !w.expects || w.sent) = true)
      (htail : SendEndTail aR aM cB hH kK cC s w trailers res)

private theorem send_end_tail_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) (trailers : Option (H × B))
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    (match trailers with
    | none => do
      let «end» ← fictionet_core.byte_stream.octets.Short.new
      let (s0, room_back) ← fictionet_core.byte_stream.octets.Short.room «end»
      let (r, e, s1) ← fictionet_proto_http1.http1.encoder.Encoder.finish kK s.encoder s0
      match r with
      | .Ok length =>
        let end2 ← fictionet_core.byte_stream.octets.Short.keep (room_back s1) length
        let self1 ← rules.Http1.send aR aM cB hH kK cC { s with encoder := e }
          (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Short end2) false)
        let self2 ← rules.Http1.finish_sending aR aM cB hH kK cC self1 w
        ok (true, self2)
      | .Err _ => ok (false, { s with encoder := e })
    | some (trailer, room) => do
      let (out, as_mut_back) ← aM.as_mut room
      let (r, e, out1) ← fictionet_proto_http1.http1.encoder.Encoder.last_chunk kK s.encoder out
      match r with
      | .Ok _ =>
        let (written, e1, out2) ← rules.write_fields hH kK e out1 trailer
        if written then
          let (r1, e2, out3) ← fictionet_proto_http1.http1.encoder.Encoder.finish kK e1 out2
          match r1 with
          | .Ok length =>
            let range ← fictionet_core.piece.Piece.new aR (as_mut_back out3)
            let range1 ← fictionet_core.piece.Piece.truncate aR range length
            let self1 ← rules.Http1.send aR aM cB hH kK cC { s with encoder := e2 }
              (Wire.Octets (fictionet_core.byte_stream.octets.Octets.Range range1) false)
            let self2 ← rules.Http1.finish_sending aR aM cB hH kK cC self1 w
            ok (true, self2)
          | .Err _ => ok (false, { s with encoder := e2 })
        else ok (false, { s with encoder := e1 })
      | .Err _ => ok (false, { s with encoder := e })) = ok res ↔
    SendEndTail aR aM cB hH kK cC s w trailers res := by
  constructor
  · intro h
    cases trailers with
    | none =>
      dsimp only at h; ok_simp h
      obtain ⟨endBuf, hnew, h⟩ := h
      obtain ⟨s0, h⟩ := h
      obtain ⟨rb, hroom, h⟩ := h
      obtain ⟨r, h⟩ := h
      obtain ⟨e, h⟩ := h
      obtain ⟨s1, hfin, h⟩ := h
      cases r with
      | Err err => ok_simp h; exact .noneErr rfl endBuf s0 s1 rb err e hnew hroom hfin h.symm
      | Ok len =>
        ok_simp h
        obtain ⟨end2, hkeep, h⟩ := h
        obtain ⟨st1, hsend, h⟩ := h
        obtain ⟨st2, hfs, h⟩ := h
        exact .noneOk rfl endBuf end2 s0 s1 rb len e st1 st2 hnew hroom hfin hkeep hsend hfs h.symm
    | some p =>
      rcases p with ⟨trailer, room⟩
      dsimp only at h; ok_simp h
      obtain ⟨out, h⟩ := h
      obtain ⟨amb, hmut, h⟩ := h
      obtain ⟨r, h⟩ := h
      obtain ⟨e, h⟩ := h
      obtain ⟨out1, hlc, h⟩ := h
      cases r with
      | Err err =>
        ok_simp h
        exact .someLastChunkErr trailer room rfl out out1 amb err e hmut hlc h.symm
      | Ok u =>
        ok_simp h
        obtain ⟨written, h⟩ := h
        obtain ⟨e1, h⟩ := h
        obtain ⟨out2, hwf, h⟩ := h
        cases written with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
          exact .someFieldsFalse trailer room rfl out out1 out2 amb u e e1 hmut hlc hwf h.symm
        | true =>
          simp only [↓reduceIte] at h; ok_simp h
          obtain ⟨r1, h⟩ := h
          obtain ⟨e2, h⟩ := h
          obtain ⟨out3, hfin, h⟩ := h
          cases r1 with
          | Err err =>
            ok_simp h
            exact .someFinishErr trailer room rfl out out1 out2 out3 amb u e e1 e2 err hmut hlc hwf hfin h.symm
          | Ok len =>
            ok_simp h
            obtain ⟨range, hnew, h⟩ := h
            obtain ⟨range1, htrunc, h⟩ := h
            obtain ⟨st1, hsend, h⟩ := h
            obtain ⟨st2, hfs, h⟩ := h
            exact .someOk trailer room rfl out out1 out2 out3 amb u e e1 e2 len range range1 st1 st2
              hmut hlc hwf hfin hnew htrunc hsend hfs h.symm
  · intro h
    cases h with
    | noneErr htr endBuf s0 s1 rb err e hnew hroom hfin hres =>
      subst htr; dsimp only; rw [hnew]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, uncurry_apply_pair]
      rw [hfin]; simp [hres]
    | noneOk htr endBuf end2 s0 s1 rb len e st1 st2 hnew hroom hfin hkeep hsend hfs hres =>
      subst htr; dsimp only; rw [hnew]; simp only [bind_ok]; rw [hroom]; simp only [bind_ok, uncurry_apply_pair]
      rw [hfin]; simp only [bind_ok, uncurry_apply_pair]; rw [hkeep]; simp only [bind_ok]
      rw [hsend]; simp only [bind_ok]; rw [hfs]; simp [hres]
    | someLastChunkErr trailer room htr out out1 amb err e hmut hlc hres =>
      subst htr; dsimp only; rw [hmut]; simp only [bind_ok, uncurry_apply_pair]; rw [hlc]; simp [hres]
    | someFieldsFalse trailer room htr out out1 out2 amb u e e1 hmut hlc hwf hres =>
      subst htr; dsimp only; rw [hmut]; simp only [bind_ok, uncurry_apply_pair]; rw [hlc]; simp only [bind_ok, uncurry_apply_pair]
      rw [hwf]; simp [hres]
    | someFinishErr trailer room htr out out1 out2 out3 amb u e e1 e2 err hmut hlc hwf hfin hres =>
      subst htr; dsimp only; rw [hmut]; simp only [bind_ok, uncurry_apply_pair]; rw [hlc]; simp only [bind_ok, uncurry_apply_pair]
      rw [hwf]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]; rw [hfin]; simp [hres]
    | someOk trailer room htr out out1 out2 out3 amb u e e1 e2 len range range1 st1 st2
        hmut hlc hwf hfin hnew htrunc hsend hfs hres =>
      subst htr; dsimp only; rw [hmut]; simp only [bind_ok, uncurry_apply_pair]; rw [hlc]; simp only [bind_ok, uncurry_apply_pair]
      rw [hwf]; simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]; rw [hfin]; simp only [bind_ok, uncurry_apply_pair]
      rw [hnew]; simp only [bind_ok]; rw [htrunc]; simp only [bind_ok]
      rw [hsend]; simp only [bind_ok]; rw [hfs]; simp [hres]

/-- Exact two-way effect lemma for `rules.Http1.send_end`. -/
theorem send_end_iff (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B))
    (res : Bool × Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.send_end aR aM cB hH kK cC s trailers = ok res ↔
    SendEndRun aR aM cB hH kK cC s trailers res := by
  constructor
  · intro h
    unfold rules.Http1.send_end at h
    cases hw : s.write with
    | Ready => rw [hw] at h; ok_simp h; exact .notBody (Or.inl hw) h.symm
    | Ended => rw [hw] at h; ok_simp h; exact .notBody (Or.inr hw) h.symm
    | Body w =>
      rw [hw] at h; dsimp only at h
      cases hblk : (core.option.Option.is_some w.left || w.close.to_close) with
      | true =>
        rw [hblk] at h; simp only [↓reduceIte, ok_eq_ok] at h
        exact .blocked w hw hblk h.symm
      | false =>
        rw [hblk] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [send_end_guard_eq] at h
        cases hguard : (s.server || !w.expects || w.sent) with
        | false =>
          rw [hguard] at h; simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at h
          exact .expectsUnsent w hw hblk hguard h.symm
        | true =>
          rw [hguard] at h; simp only [↓reduceIte] at h
          rw [← hw] at h
          cases trailers with
          | none => exact .run w hw hblk hguard ((send_end_tail_iff aR aM cB hH kK cC s w none res).mp h)
          | some p =>
            rcases p with ⟨trailer, room⟩
            exact .run w hw hblk hguard ((send_end_tail_iff aR aM cB hH kK cC s w (some (trailer, room)) res).mp h)
  · intro h
    unfold rules.Http1.send_end
    cases h with
    | notBody hw hres => rcases hw with hw | hw <;> simp [hw, hres]
    | blocked w hw hblk hres =>
      rw [hw]; dsimp only; rw [hblk]; simp only [↓reduceIte, hres]
    | expectsUnsent w hw hblk hguard hres =>
      rw [hw]; dsimp only; rw [hblk]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [send_end_guard_eq]; simp [hguard, hres]
    | run w hw hblk hguard htail =>
      rw [hw]; dsimp only; rw [hblk]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [send_end_guard_eq]; simp only [hguard, ↓reduceIte]
      rw [← hw]
      cases trailers with
      | none => exact (send_end_tail_iff aR aM cB hH kK cC s w none res).mpr htail
      | some p =>
        rcases p with ⟨trailer, room⟩
        exact (send_end_tail_iff aR aM cB hH kK cC s w (some (trailer, room)) res).mpr htail

/-- Postcondition of `rules.Http1.send_end` when it finishes a body. -/
structure SendEndFinish (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (w : Sending) (s1 : Http1 B H K C HEAD LINES PENDING USER WIRE) : Prop where
  write_eq : s.write = .Body w
  finish : rules.Http1.finish_sending aR aM cB hH kK cC s1 w = ok s'
  core : SameCore s s1
  user : s1.user = s.user

theorem send_end_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (trailers : Option (H × B)) :
    Ok (rules.Http1.send_end aR aM cB hH kK cC s trailers) fun p =>
      (p.1 = false ∧ SameCore s p.2 ∧ p.2.user = s.user) ∨
      (p.1 = true ∧ ∃ w s1, SendEndFinish aR aM cB hH kK cC s p.2 w s1) := by
  intro p h
  cases (send_end_iff aR aM cB hH kK cC s trailers p).mp h with
  | notBody _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
  | blocked _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
  | expectsUnsent _ _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
  | run w hw _ _ htail =>
    cases htail with
    | noneErr _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
    | someLastChunkErr _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
    | someFieldsFalse _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
    | someFinishErr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hres => rw [hres]; exact Or.inl ⟨rfl, SameCore.of_rfl, rfl⟩
    | noneOk _ _ _ _ _ _ _ e st1 st2 _ _ _ _ hsend hfs hres =>
      obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e } _ st1 hsend
      rw [hres]
      exact Or.inr ⟨rfl, w, st1, {
        write_eq := hw, finish := hfs,
        core := { server := sc.server, config := sc.config, rules := sc.rules,
                  read := sc.read, write := sc.write, connection := sc.connection,
                  decoder := sc.decoder, reading := sc.reading, segment := sc.segment,
                  carry := sc.carry, below := sc.below, exchanges := sc.exchanges,
                  oldest := sc.oldest, handoff := sc.handoff },
        user := hu
      }⟩
    | someOk _ _ _ _ _ _ _ _ _ _ _ e2 _ _ _ st1 st2 _ _ _ _ _ _ hsend hfs hres =>
      obtain ⟨sc, hu⟩ := send_core aR aM cB hH kK cC { s with encoder := e2 } _ st1 hsend
      rw [hres]
      exact Or.inr ⟨rfl, w, st1, {
        write_eq := hw, finish := hfs,
        core := { server := sc.server, config := sc.config, rules := sc.rules,
                  read := sc.read, write := sc.write, connection := sc.connection,
                  decoder := sc.decoder, reading := sc.reading, segment := sc.segment,
                  carry := sc.carry, below := sc.below, exchanges := sc.exchanges,
                  oldest := sc.oldest, handoff := sc.handoff },
        user := hu
      }⟩

end SendEndEffect

end Http1EngineRuns
