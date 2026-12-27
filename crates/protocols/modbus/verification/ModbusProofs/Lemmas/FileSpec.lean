import ModbusProofs.Lemmas.ReadSpec

open Wire

namespace ModbusFileSpec

/-- Interpret complete groups of seven octets as their four numeric fields.
This projection makes no request, address or quantity check. -/
def records : Bytes → List Modbus.FileReadSub
  | r :: f1 :: f0 :: a1 :: a0 :: n1 :: n0 :: rest =>
    ⟨r, Modbus.be16 f1 f0, Modbus.be16 a1 a0, Modbus.be16 n1 n0⟩ :: records rest
  | _ => []

theorem records_parse (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs → records bs = subs := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 a1 a0 n1 n0 rest ih =>
    intro subs h
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [records, ih tail ht]
  | case2 => intro subs h; cases h; rfl
  | case3 => intro subs h; cases h

theorem parse_length (bs : Bytes) : ∀ subs,
    Modbus.parseReadSubs bs = some subs → bs.length = 7 * subs.length := by
  fun_induction Modbus.parseReadSubs bs with
  | case1 r f1 f0 a1 a0 n1 n0 rest ih =>
    intro subs h
    obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    have hl := ih tail ht
    simp only [List.length_cons]
    omega
  | case2 => intro subs h; cases h; rfl
  | case3 => intro subs h; cases h

theorem parse_exists : ∀ bs : Bytes, bs.length % 7 = 0 →
    ∃ subs, Modbus.parseReadSubs bs = some subs
  | [], _ => ⟨[], rfl⟩
  | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h |
    [_, _, _, _, _], h | [_, _, _, _, _, _], h => by simp at h
  | r :: f1 :: f0 :: a1 :: a0 :: n1 :: n0 :: rest, h => by
    have hr : rest.length % 7 = 0 := by simp only [List.length_cons] at h; omega
    obtain ⟨tail, ht⟩ := parse_exists rest hr
    simp only [Modbus.parseReadSubs, ht, Option.map_some]
    exact ⟨_, rfl⟩

def charge (subs : List Modbus.FileReadSub) : Nat :=
  (subs.map fun s => 2 + 2 * s.recordLength).sum

def fields (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  match data with
  | bc :: body =>
    if ¬(7 ≤ bc.val ∧ bc.val ≤ 245) then .error .byteCountOutOfRange
    else if body.length ≠ bc.val then .error .lengthMismatch
    else match Modbus.parseReadSubs body with
      | none => .error .byteCountOutOfRange
      | some subs =>
        if Modbus.readFileResponseSize subs > 247 then .error .responseTooLong
        else .ok (.readFileRecord subs)
  | [] => .error .lengthMismatch

def read (data : Bytes) : Except Modbus.RequestError Modbus.Request :=
  if 252 < data.length then .error .pduTooLong else
  match data with
  | [] => .error .lengthMismatch
  | bc :: body =>
    if bc.val < 7 then .error .byteCountOutOfRange
    else if 245 < bc.val then .error .byteCountOutOfRange
    else if data.length ≠ 1 + bc.val then .error .lengthMismatch
    else if body.length % 7 ≠ 0 then .error .byteCountOutOfRange
    else match Modbus.parseReadSubs body with
      | none => .error .byteCountOutOfRange
      | some subs =>
        if 245 < charge subs then .error .responseTooLong
        else if (Modbus.Request.readFileRecord subs).staticAddressOk then
          .ok (.readFileRecord subs)
        else .error .addressOutOfRange

private def after : Except Modbus.RequestError Modbus.Request →
    Except Modbus.RequestError Modbus.Request
  | .error e => .error e
  | .ok q => if q.staticAddressOk then .ok q else .error .addressOutOfRange

theorem decode_file (data : Bytes) :
    Modbus.decodeRequest (byte 20 :: data) = read data := by
  have heq : Modbus.decodeRequest (byte 20 :: data) =
      after (if data.length + 1 > 253 then .error .pduTooLong else fields data) := rfl
  rw [heq]
  by_cases hl : 252 < data.length
  · simp [read, after, hl, show 253 < data.length + 1 by omega]
  simp only [read, hl, show ¬253 < data.length + 1 by omega, ↓reduceIte]
  cases data with
  | nil => rfl
  | cons bc body =>
    by_cases hmin : bc.val < 7
    · simp [fields, after, hmin, show ¬7 ≤ bc.val by omega]
    simp only [hmin, ↓reduceIte]
    by_cases hmax : 245 < bc.val
    · simp [fields, after, hmax, show ¬bc.val ≤ 245 by omega]
    simp only [hmax, ↓reduceIte]
    have hrange : 7 ≤ bc.val ∧ bc.val ≤ 245 := by omega
    simp only [fields]
    by_cases hlen : body.length = bc.val
    · simp only [hlen, ne_eq, not_true_eq_false, ↓reduceIte,
        List.length_cons, show bc.val + 1 = 1 + bc.val by omega]
      by_cases hdiv : body.length % 7 = 0
      · obtain ⟨subs, hs⟩ := parse_exists body hdiv
        have hdiv' : bc.val % 7 = 0 := by rw [← hlen]; exact hdiv
        have he : (247 < 2 + charge subs) ↔ 245 < charge subs := by omega
        simp [after, hrange, hdiv', hs,
          show Modbus.readFileResponseSize subs = 2 + charge subs from rfl, he]
        split_ifs <;> simp_all
      · have hn : Modbus.parseReadSubs body = none := by
          cases hs : Modbus.parseReadSubs body with
          | none => rfl
          | some subs => have hp := parse_length body subs hs; omega
        simp only [hn, after]
        simp only [hlen] at hdiv
        simp [hdiv]
    · have hlen' : body.length + 1 ≠ 1 + bc.val := by omega
      simp [hlen, hlen', hrange, after]

#print axioms parse_length
#print axioms parse_exists
#print axioms decode_file

end ModbusFileSpec
