import DnsEngine.Effect.Responder.Store.Scan
import DnsEngine.Effect.Responder.Store.Try

/-! # `Server::block`, the one place proofs read it

`block` refuses a name that is not valid (`names::valid`, `Name`), one at or
above data any zone holds (`any_data_below`, `Blocked`), and a full blocked
arena (`NoRoom`); else it appends the name to the octets arena (`append`,
whose refusal it passes on) and writes a blocked row for it at
`blocked_len`, counted. `block_effect` states it as `Block.Run`; the
server it leaves is the one `append` left with the blocked arena and count
changed, every other part kept. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The name `nm` is valid, holds no data at or below it, and the blocked arena
(`rows`) has room. -/
inductive Block.Room (s : responder.Server M Z R B O S X) (nm : Slice U8)
    (rows : Slice responder.BlockedRow) : Prop
  | mk (valid : responder.names.valid nm = ok true)
      (noData : responder.store.Server.any_data_below MI s nm = ok false)
      (view : MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked = ok rows)
      (room : ¬ s.blocked_len >= Slice.len rows)

/-- What `block` answers and the server it leaves. -/
inductive Block.Run (s : responder.Server M Z R B O S X) (nm : Slice U8) :
    core.result.Result Unit responder.Refusal → responder.Server M Z R B O S X → Prop
  | invalid (invalid : responder.names.valid nm = ok false) :
      Block.Run s nm (core.result.Result.Err responder.Refusal.Name) s
  | hasData (valid : responder.names.valid nm = ok true)
      (data : responder.store.Server.any_data_below MI s nm = ok true) :
      Block.Run s nm (core.result.Result.Err responder.Refusal.Blocked) s
  | full {rows : Slice responder.BlockedRow} (valid : responder.names.valid nm = ok true)
      (noData : responder.store.Server.any_data_below MI s nm = ok false)
      (view : MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref s.arenas.blocked = ok rows)
      (full : s.blocked_len >= Slice.len rows) :
      Block.Run s nm (core.result.Result.Err responder.Refusal.NoRoom) s
  | noOctets {rows : Slice responder.BlockedRow} {e : responder.Refusal}
      {s1 : responder.Server M Z R B O S X} (room : Block.Room MI s nm rows)
      (append : responder.store.Server.append MI s nm = ok (core.result.Result.Err e, s1)) :
      Block.Run s nm (core.result.Result.Err e) s1
  | added {rows : Slice responder.BlockedRow} {at_ : Usize} {s1 : responder.Server M Z R B O S X}
      {arena arena' : Slice responder.BlockedRow} {back : Slice responder.BlockedRow → B}
      {row : responder.BlockedRow} {n : Usize} (room : Block.Room MI s nm rows)
      (append : responder.store.Server.append MI s nm = ok (core.result.Result.Ok at_, s1))
      (open_ : MI.coreconvertAsMutSelf_BlockedSliceBlockedRowInst.as_mut s1.arenas.blocked =
        ok (arena, back))
      (rowName : row.name = at_) (rowLen : row.len = Slice.len nm)
      (write : Slice.update arena s1.blocked_len row = ok arena')
      (count : s1.blocked_len + 1#usize = ok n) :
      Block.Run s nm (core.result.Result.Ok ())
        { s1 with blocked_len := n, arenas := { s1.arenas with blocked := back arena' } }

/-- The effect of `Server::block`. -/
theorem block_effect (s : responder.Server M Z R B O S X) (nm : Slice U8)
    (r : core.result.Result Unit responder.Refusal) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.block MI s nm = ok (r, s') ↔ Block.Run MI s nm r s' := by
  unfold responder.store.Server.block
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := bind_ok_iff.mp h
    cases b
    · rw [ite_no Bool.false_ne_true] at h
      have e := DnsEffect.Lib.ok_inj h
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact Block.Run.invalid hb
    · rw [ite_yes rfl] at h
      obtain ⟨b1, hb1, h⟩ := bind_ok_iff.mp h
      cases b1
      · rw [ite_no Bool.false_ne_true] at h
        obtain ⟨rows, hrows, h⟩ := bind_ok_iff.mp h
        by_cases hf : s.blocked_len >= Slice.len rows
        · have h' : (if s.blocked_len >= Slice.len rows then _ else _) = ok (r, s') := h
          rw [ite_yes hf] at h'
          have e := DnsEffect.Lib.ok_inj h'
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact Block.Run.full hb hb1 hrows hf
        · have h' : (if s.blocked_len >= Slice.len rows then _ else _) = ok (r, s') := h
          rw [ite_no hf] at h'
          have room := Block.Room.mk hb hb1 hrows hf
          obtain ⟨p, hp, h'⟩ := bind_ok_iff.mp h'
          obtain ⟨r1, s1⟩ := p
          obtain ⟨cf, hcf, h'⟩ := bind_ok_iff.mp h'
          cases r1 with
          | Ok at_ =>
            rw [branch_ok] at hcf
            have ecf := DnsEffect.Lib.ok_inj hcf
            subst ecf
            obtain ⟨m, hm, h'⟩ := bind_ok_iff.mp h'
            obtain ⟨arena, back⟩ := m
            obtain ⟨arena', hw, h'⟩ := bind_ok_iff.mp h'
            obtain ⟨n, hn, h'⟩ := bind_ok_iff.mp h'
            have e := DnsEffect.Lib.ok_inj h'
            simp only [Prod.mk.injEq] at e
            obtain ⟨e1, e2⟩ := e
            subst e1 e2
            exact Block.Run.added room hp hm rfl rfl hw hn
          | Err e =>
            rw [branch_err] at hcf
            have ecf := DnsEffect.Lib.ok_inj hcf
            subst ecf
            obtain ⟨r2, hr2, h'⟩ := bind_ok_iff.mp h'
            rw [from_residual_err] at hr2
            have er := DnsEffect.Lib.ok_inj hr2
            subst er
            have e := DnsEffect.Lib.ok_inj h'
            simp only [Prod.mk.injEq] at e
            obtain ⟨e1, e2⟩ := e
            subst e1 e2
            exact Block.Run.noOctets room hp
      · rw [ite_yes rfl] at h
        have e := DnsEffect.Lib.ok_inj h
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        exact Block.Run.hasData hb hb1
  · intro hr
    cases hr with
    | invalid hb => simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | hasData hb hb1 => simp only [hb, bind_ok, ↓reduceIte, hb1]
    | full hb hb1 hrows hf => simp only [hb, bind_ok, ↓reduceIte, hb1, Bool.false_eq_true, hrows,
        ite_yes hf]
    | noOctets room hp =>
      cases room with
      | mk hb hb1 hrows hf =>
        simp only [hb, bind_ok, ↓reduceIte, hb1, Bool.false_eq_true, hrows, ite_no hf, hp,
          uncurry_apply_pair, branch_err, from_residual_err]
    | @added rows at_ s1 arena arena' back row n room hp hm hname hlen hw hn =>
      cases room with
      | mk hb hb1 hrows hf =>
        obtain ⟨rn, rl⟩ := row
        simp only at hname hlen
        subst hname hlen
        simp only [hb, bind_ok, ↓reduceIte, hb1, Bool.false_eq_true, hrows, ite_no hf, hp,
          uncurry_apply_pair, branch_ok, hm, hw, hn]

end DnsEffect.Responder.Store
