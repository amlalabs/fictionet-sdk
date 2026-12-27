module

public import FictionetProtoHttp1
import all FictionetProtoHttp1.Groups.http1_numeral_Numeral_new
import all FictionetProtoHttp1.Groups.http1_chunk_line_ChunkLine_new
import all FictionetProtoHttp1.Groups.http1_head_span
import all FictionetProtoHttp1.Groups.http1_head_bodiless
import all FictionetProtoHttp1.Groups.http1_head_response_head

/-! # Sole-owner specs for head and numeral constructors shared with `Http1DecoderBody` -/

@[expose] public section

namespace Http1DecoderBody

open Aeneas Aeneas.Std Result
open fictionet_proto_http1

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β} :
    Std.bind x f = ok r ↔ ∃ a, x = ok a ∧ f a = ok r := by
  constructor
  · intro h
    induction x using Result.cases with
    | ret a => exact ⟨a, rfl, by simpa using h⟩
    | vis i k => simp at h
    | div => simp at h
  · rintro ⟨a, rfl, h⟩
    simpa using h

private theorem bind_congr {α β : Type} (x : Result α) {f g : α → Result β}
    (h : ∀ a, f a = g a) : Std.bind x f = Std.bind x g := by
  congr 1
  funext a
  exact h a

theorem numeral_new_eq (most : U64) :
    http1.numeral.Numeral.new most = ok ⟨most, 0#u64, false, false⟩ := by rfl

theorem chunk_line_new_eq (most : U64) (mode : Bool) :
    http1.chunk_line.ChunkLine.new most mode =
      ok ⟨.Start, false, mode, ⟨most, 0#u64, false, false⟩, false, none⟩ := by
  unfold http1.chunk_line.ChunkLine.new
  rw [numeral_new_eq]
  simp only [Std.bind_ok]

theorem head_span_eq (s e : Usize) :
    http1.head.span s e = ok ⟨s, e⟩ := by rfl

theorem bodiless_eq (asked : http1.head.Asked) (status : U16) :
    http1.head.bodiless asked status =
      (let b := match asked with | .Connect => true | _ => false
       let b1 := match asked with | .Head => true | _ => false
       if ((b1 || ((status >= 100#u16) && (status <= 199#u16))) || (status = 204#u16)) ||
           (status = 304#u16) then
         if status = 101#u16 then ok (some http1.head.BodyKind.Switched)
         else if b && ((status >= 200#u16) && (status <= 299#u16)) then
           ok (some http1.head.BodyKind.Tunnel)
         else ok (some http1.head.BodyKind.None)
       else if b && ((status >= 200#u16) && (status <= 299#u16)) then
         ok (some http1.head.BodyKind.Tunnel)
       else ok none) := by
  unfold http1.head.bodiless
  cases asked <;> simp only [Std.bind_ok]

theorem bodiless_some (a : http1.head.Asked) (s : U16) {k : http1.head.BodyKind}
    (h : http1.head.bodiless a s = ok (some k)) :
    k = .None ∨ k = .Switched ∨ k = .Tunnel := by
  rw [bodiless_eq] at h
  cases a <;> simp only at h <;> split at h <;>
    (repeat' split at h) <;> simp_all

theorem bodiless_interim (a : http1.head.Asked) (s : U16) (h1 : 100 ≤ s.val) (h2 : s.val ≤ 199) :
    http1.head.bodiless a s ≠ ok none := by
  intro h
  rw [bodiless_eq] at h
  cases a <;> simp only at h <;> split at h <;>
    (repeat' split at h) <;> simp_all

theorem bodiless_100 (a : http1.head.Asked) :
    http1.head.bodiless a 100#u16 = ok (some http1.head.BodyKind.None) := by
  rw [bodiless_eq]
  cases a <;> simp

theorem bodiless_200_other :
    http1.head.bodiless .Other 200#u16 = ok none := by
  rw [bodiless_eq]
  simp

theorem response_head_eq (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) :
    http1.head.response_head bytes lines rows count asked read = (do
      let base ← lift (UScalar.cast .Usize lines.start.start)
      let i ← lift (UScalar.cast .Usize lines.start.end)
      let first ← http1.class.part bytes base i
      let o ← http1.start.status_line first lines.start.clean
      match o with
      | none =>
        ok (core.result.Result.Err none, rows, http1.head.ResponseHead.EMPTY)
      | some line =>
        let («section», rows1) ← http1.head.field_section bytes rows count
        if («section».bad || «section».ws_colon) || «section».continuation
        then ok (core.result.Result.Err none, rows1, http1.head.ResponseHead.EMPTY)
        else
          let i1 ← lift (core.num.Usize.wrapping_add base line.reason)
          let i2 ← lift (UScalar.cast .Usize lines.start.end)
          let s ← http1.head.span i1 i2
          let i3 ← http1.head.lines_of «section» http1.field.TRANSFER_ENCODING
          let b ← http1.start.Version.is_10 line.version
          let i4 ← http1.head.first_of «section» http1.field.CONNECTION
          let options ← http1.field.connection bytes rows1 i4 false
          let keeps ← http1.head.persists options line.version
          let i5 ← http1.head.first_of «section» http1.field.UPGRADE
          let b1 ← http1.field.upgrade bytes rows1 i5
          let o1 ← http1.head.bodiless asked line.code
          match o1 with
          | none =>
            let framed ← http1.head.framing bytes rows1 «section» false false core.num.U64.MAX
            if framed.exceeds
            then
              ok (core.result.Result.Err none, rows1,
                { http1.head.ResponseHead.EMPTY with
                    version := line.version, status := line.code, reason := s,
                    connection_close := options.close, connection_upgrade := options.upgrade,
                    upgrade := b1, transfer_encoding := (i3 != 0#usize) })
            else
              match framed.kind with
              | core.result.Result.Ok kind =>
                let a ← http1.head.follows kind (b && (i3 != 0#usize)) keeps
                ok (core.result.Result.Ok (), rows1,
                  { version := line.version, status := line.code, reason := s, kind,
                    codings := framed.codings, after := a,
                    connection_close := options.close, connection_upgrade := options.upgrade,
                    upgrade := b1, transfer_encoding := (i3 != 0#usize) })
              | core.result.Result.Err error =>
                ok (core.result.Result.Err (some error), rows1,
                  { http1.head.ResponseHead.EMPTY with
                      version := line.version, status := line.code, reason := s,
                      connection_close := options.close, connection_upgrade := options.upgrade,
                      upgrade := b1, transfer_encoding := (i3 != 0#usize) })
          | some kind =>
            let a ← http1.head.follows kind (b && (i3 != 0#usize)) keeps
            ok (core.result.Result.Ok (), rows1,
              { http1.head.ResponseHead.EMPTY with
                  version := line.version, status := line.code, reason := s, kind, after := a,
                  connection_close := options.close, connection_upgrade := options.upgrade,
                  upgrade := b1, transfer_encoding := (i3 != 0#usize) })) := by
  unfold http1.head.response_head
  apply bind_congr; intro base
  apply bind_congr; intro i
  apply bind_congr; intro first
  apply bind_congr; intro o
  cases o with
  | none => rfl
  | some line =>
    apply bind_congr; rintro ⟨«section», rows1⟩
    simp only [uncurry_apply_pair]
    cases ((«section».bad || «section».ws_colon) || «section».continuation)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      apply bind_congr; intro i1
      apply bind_congr; intro i2
      apply bind_congr; intro s
      apply bind_congr; intro i3
      apply bind_congr; intro b
      apply bind_congr; intro i4
      apply bind_congr; intro options
      apply bind_congr; intro keeps
      apply bind_congr; intro i5
      apply bind_congr; intro b1
      apply bind_congr; intro o1
      cases o1 with
      | some kind => rfl
      | none =>
        apply bind_congr; intro framed
        cases framed.exceeds
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases framed.kind <;> rfl
        · simp only [↓reduceIte]
    · simp only [↓reduceIte]

theorem response_head_interim (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) {u : Unit} {rows' : Slice http1.lines.Row}
    {rh : http1.head.ResponseHead}
    (h : http1.head.response_head bytes lines rows count asked read =
      ok (core.result.Result.Ok u, rows', rh))
    (h1 : 100 ≤ rh.status.val) (h2 : rh.status.val ≤ 199) :
    rh.kind = .None ∨ rh.kind = .Switched ∨ rh.kind = .Tunnel := by
  rw [response_head_eq] at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨first, _, h⟩ := bind_eq_ok.mp h
  obtain ⟨o, _, h⟩ := bind_eq_ok.mp h
  rcases o with _ | line
  · simp at h
  obtain ⟨⟨sec, rows1⟩, _, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  split at h
  · simp at h
  repeat' (first
    | (rw [bind_eq_ok] at h; obtain ⟨_, _, h⟩ := h)
    | (split at h))
  all_goals first
    | (simp at h; done)
    | (simp only [Result.ok.injEq, Prod.mk.injEq] at h
       obtain ⟨_, _, rfl⟩ := h
       first
         | exact absurd ‹http1.head.bodiless _ _ = ok none› (bodiless_interim _ _ h1 h2)
         | exact bodiless_some _ _ ‹_›)

theorem response_head_interim' (bytes : Slice U8) (lines : http1.lines.Scanner)
    (rows : Slice http1.lines.Row) (count : Usize) (asked : http1.head.Asked)
    (read : http1.head.ResponseHead) {u : Unit}
    {r : core.result.Result Unit (Option http1.head.FramingError) × Slice http1.lines.Row ×
      http1.head.ResponseHead}
    (h : http1.head.response_head bytes lines rows count asked read = ok r)
    (hr : r.1 = core.result.Result.Ok u)
    (h1 : 100 ≤ r.2.2.status.val) (h2 : r.2.2.status.val ≤ 199) :
    r.2.2.kind = .None ∨ r.2.2.kind = .Switched ∨ r.2.2.kind = .Tunnel := by
  obtain ⟨a, b, c⟩ := r
  simp only at hr h1 h2 ⊢
  subst hr
  exact response_head_interim _ _ _ _ _ _ h h1 h2

end Http1DecoderBody
