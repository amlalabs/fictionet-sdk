import Http1Engine.Effect.Http1.WrittenLoops
import Http1Engine.Effect.Http1.RetryKnownFields
import Http1LengthDigits

/-! # The fields of the error responses the engine writes itself

Such a response has no content and closes the connection: Content-Length is
zero, Connection says `close`, and Date is there when there is a clock. -/

open Aeneas Aeneas.Std Result fictionet_proto_http1
open Http1Bridge Http1Rfc Http1Spec Http1Spec.Ref http1.send

set_option autoImplicit false

namespace Http1EnginePorts.Sender

def errorFields (date : Option Bytes) : List Http1Spec.Field :=
  ⟨str "Content-Length", str "0"⟩ :: ((date.map (Http1Spec.Field.mk (str "Date"))).toList ++
    [⟨str "Connection", str "close"⟩])

namespace errorFields

variable {date : Option Bytes}

theorem names {P : Bytes → Prop}
    (each : ∀ n ∈ [str "Content-Length", str "Date", str "Connection"], P n) :
    ∀ f ∈ errorFields date, P f.name := by
  intro f mem
  cases date <;> simp [errorFields] at mem <;> rcases mem with rfl | rfl | rfl <;>
    exact each _ (by simp)

/-- A field the engine does not write is not there. -/
theorem values_other {n : Bytes} (other : ∀ m ∈ [str "Content-Length", str "Date",
    str "Connection"], ciEq m n = false) : valuesOf (errorFields date) n = [] := by
  rw [valuesOf, List.filter_eq_nil_iff.mpr fun f mem => by simp [names other f mem], List.map_nil]

theorem connection : combinedValue (errorFields date) (str "Connection") = some (str "close") := by
  have length : ciEq (str "Content-Length") (str "Connection") = false := by decide +kernel
  have clock : ciEq (str "Date") (str "Connection") = false := by decide +kernel
  have self : ciEq (str "Connection") (str "Connection") = true := by decide +kernel
  cases date <;> simp [errorFields, combinedValue, valuesOf, length, clock, self]

theorem length : combinedValue (errorFields date) (str "Content-Length") = some (str "0") := by
  have self : ciEq (str "Content-Length") (str "Content-Length") = true := by decide +kernel
  have clock : ciEq (str "Date") (str "Content-Length") = false := by decide +kernel
  have close : ciEq (str "Connection") (str "Content-Length") = false := by decide +kernel
  cases date <;> simp [errorFields, combinedValue, valuesOf, clock, close, self]

/-- Only the first line has the length. -/
theorem after_length : ∀ f ∈ (date.map (Http1Spec.Field.mk (str "Date"))).toList ++
    [⟨str "Connection", str "close"⟩], ciEq f.name (str "Content-Length") = false := by
  have clock : ciEq (str "Date") (str "Content-Length") = false := by decide +kernel
  have close : ciEq (str "Connection") (str "Content-Length") = false := by decide +kernel
  cases date <;> simp [clock, close]

theorem dates : valuesOf (errorFields date) (str "Date") = date.toList := by
  have length : ciEq (str "Content-Length") (str "Date") = false := by decide +kernel
  have self : ciEq (str "Date") (str "Date") = true := by decide +kernel
  have close : ciEq (str "Connection") (str "Date") = false := by decide +kernel
  cases date <;> simp [errorFields, valuesOf, length, close, self]

end errorFields

variable {h : Headers} {src : Slice http1.lines.Row} {date : Option Bytes}

private theorem size {s : Slice U8} {n : Usize} {b : Bytes} (eq : sb s = b) (len : b.length = n.val) :
    s.len = n :=
  UScalar.eq_of_val_eq (by rw [Slice.len_val, ← len, ← eq, sb, Http1ChunkLine.specBytes_length])

private theorem length_known {nm v : Slice U8} (called : sb nm = str "Content-Length")
    (value : sb v = str "0") : http1.send.known_field nm v = ok true := by
  obtain ⟨e, port, stop⟩ := port_spec v 0#usize
  have ended : e = 1#usize := UScalar.eq_of_val_eq (by
    rw [stop, UScalar.ofNatCore_val_eq, List.drop_zero]
    change 0 + ((sb v).takeWhile isDigit).length = 1
    rw [value]
    decide +kernel)
  have word : lowerBytes (str "Content-Length") = sb (Array.to_slice (Array.make 14#usize [99#u8,
      111#u8, 110#u8, 116#u8, 101#u8, 110#u8, 116#u8, 45#u8, 108#u8, 101#u8, 110#u8, 103#u8,
      116#u8, 104#u8])) := by decide +kernel
  have filled : v.val ≠ [] := fun nil =>
    absurd (value.symm.trans (show sb v = [] by rw [sb, nil]; rfl)) (by decide +kernel)
  have one := size (n := 1#usize) value (by decide +kernel)
  simp [http1.send.known_field, size (n := 14#usize) called (by decide +kernel), lift, same_spec,
    called, word, core.slice.Slice.is_empty, one, port, ended, filled]

private theorem date_known {nm v : Slice U8} (called : sb nm = str "Date")
    (stamp : (parseImfFixdate (sb v)).isSome = true) : http1.send.known_field nm v = ok true := by
  have host : decide (lowerBytes (str "Date") = sb (Array.to_slice (Array.make 4#usize [104#u8,
      111#u8, 115#u8, 116#u8]))) = false := by decide +kernel
  have word : decide (lowerBytes (str "Date") = sb (Array.to_slice (Array.make 4#usize [100#u8,
      97#u8, 116#u8, 101#u8]))) = true := by decide +kernel
  simp only [http1.send.known_field, size (n := 4#usize) called (by decide +kernel), lift, same_spec,
    called, host, word, bind_ok, UScalar.ofNatCore_val_eq,
    Bool.false_eq_true, ↓reduceIte, SendDate.imf_fixdate_spec, stamp]

private theorem close_known {nm v : Slice U8} (called : sb nm = str "Connection")
    (value : sb v = str "close") : http1.send.known_field nm v = ok true := by
  have word : lowerBytes (str "Connection") = sb (Array.to_slice (Array.make 10#usize [99#u8,
      111#u8, 110#u8, 110#u8, 101#u8, 99#u8, 116#u8, 105#u8, 111#u8, 110#u8])) := by decide +kernel
  have small : v.val.length < 2 ^ 32 := by
    rw [← Http1ChunkLine.specBytes_length]
    change (sb v).length < _
    rw [value]
    decide +kernel
  have list : senderTokenListB (str "close") = true := by decide +kernel
  simp only [http1.send.known_field, size (n := 10#usize) called (by decide +kernel), lift,
    same_spec, called, word, bind_ok, UScalar.ofNatCore_val_eq, decide_true, ↓reduceIte,
    SendTokenList.token_list_sender v small, value, list]

/-- Each of the three fields has a value a sender may write. -/
theorem error_known (stamp : ∀ d ∈ date, (parseImfFixdate d).isSome = true) (nm v : Slice U8)
    (mem : Http1Spec.Field.mk (sb nm) (sb v) ∈ errorFields date) :
    http1.send.known_field nm v = ok true := by
  simp only [errorFields, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    Http1Spec.Field.mk.injEq] at mem
  rcases mem with length | clock | close
  · exact length_known length.1 length.2
  · cases date <;> simp at clock
    exact date_known clock.1 (stamp _ (by rw [clock.2]; rfl))
  · exact close_known close.1 close.2

/-- The names of the three fields differ. -/
theorem error_distinct (chain : Chained h src (errorFields date))
    (count : h.count.val = (errorFields date).length) : Distinct h := by
  intro i j inside before a b readA readB
  obtain ⟨_, ranA, nameA⟩ := chain.name i (by omega)
  obtain ⟨_, ranB, nameB⟩ := chain.name j (by omega)
  cases Result.ok_injective (readA.symm.trans ranA)
  cases Result.ok_injective (readB.symm.trans ranB)
  rw [nameA, nameB]
  have apart : (errorFields date).Pairwise fun f g => ciEq f.name g.name = false := by
    have dated : ciEq (str "Content-Length") (str "Date") = false := by decide +kernel
    have closed : ciEq (str "Content-Length") (str "Connection") = false := by decide +kernel
    have clock : ciEq (str "Date") (str "Connection") = false := by decide +kernel
    cases date <;> simp [errorFields, dated, closed, clock]
  exact List.pairwise_iff_getElem.mp apart _ _ _ _ before

end Http1EnginePorts.Sender
