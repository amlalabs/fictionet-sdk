import Http1RfcSendBody

open Aeneas Aeneas.Std Result fictionet_proto_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {K : Type} {LINES : Usize}

/-- A request line writes the method and target, two spaces, the version, and CRLF. -/
theorem request_line_filled (inst : http1.send.Knowledge K)
    {e e' : http1.encoder.Encoder K LINES} {out out' method target : Slice U8}
    {version : http1.start.Version}
    (run : http1.encoder.Encoder.request_line inst e out method target version =
      ok (.Ok (), e', out')) :
    e'.filled.val = 12 + method.length + target.length := by
  obtain ⟨_, steps⟩ := Http1Bridge.Encoder.request_line_ok_steps inst run
  obtain ⟨methodEnd, targetStart, targetEnd, steps⟩ := steps
  obtain ⟨versionStart, versionEnd, lineEnd, steps⟩ := steps
  obtain ⟨_, _, _, steps⟩ := steps
  obtain ⟨_, _, _, steps⟩ := steps
  obtain ⟨versionBytes, _, steps⟩ := steps
  obtain ⟨methodWrite, spaceBefore, targetWrite, steps⟩ := steps
  obtain ⟨spaceAfter, _, versionWrite, steps⟩ := steps
  obtain ⟨_, _, _, steps⟩ := steps
  obtain ⟨_, crlfWrite, filled⟩ := steps
  have methodBytes : methodEnd.val = method.val.length := by
    have length := (Http1Rfc.SendBody.write_some methodWrite).1
    change methodEnd.val = 0 + method.val.length at length
    simpa only [Nat.zero_add] using length
  have firstSpace : targetStart.val = methodEnd.val + 1 :=
    (Http1Rfc.SendBody.write_some spaceBefore).1
  have targetBytes : targetEnd.val = targetStart.val + target.val.length :=
    (Http1Rfc.SendBody.write_some targetWrite).1
  have secondSpace : versionStart.val = targetEnd.val + 1 :=
    (Http1Rfc.SendBody.write_some spaceAfter).1
  have versionLength : versionEnd.val = versionStart.val + 8 := by
    have length := (Http1Rfc.SendBody.write_some versionWrite).1
    rwa [Http1Bridge.Encoder.to_slice_val, versionBytes.property] at length
  have crlf : lineEnd.val = versionEnd.val + 2 :=
    (Http1Rfc.SendBody.write_some crlfWrite).1
  rw [filled]
  change lineEnd.val = 12 + method.val.length + target.val.length
  omega

/-- Completing a head appends the empty line and returns its end. -/
theorem head_length (inst : http1.send.Knowledge K)
    {e e' : http1.encoder.Encoder K LINES} {out out' : Slice U8}
    {context : http1.send.SendContext} {kind : http1.head.BodyKind} {n : Usize}
    (run : http1.encoder.Encoder.head inst e out context kind = ok (.Ok n, e', out')) :
    n.val = e.filled.val + 2 := by
  cases state : e.state
  case Head =>
    unfold http1.encoder.Encoder.head at run
    simp [state, lift, Std.Array.to_slice_mut] at run
    split at run
    · simp [Http1Bridge.Encoder.refuse_eq] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    simp at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · simp [Http1Bridge.Encoder.refuse_eq] at run
    obtain ⟨⟨written, _⟩, wrote, run⟩ := Library.bind_ok_inv run
    cases written with
    | none => simp [Http1Bridge.Encoder.refuse_eq] at run
    | some stop =>
      have stopLength : stop.val = e.filled.val + 2 := (Http1Rfc.SendBody.write_some wrote).1
      cases kind <;> simp at run
      case Length =>
        split at run <;> simp at run <;> exact run.1.symm ▸ stopLength
      all_goals exact run.1.symm ▸ stopLength
  all_goals
    unfold http1.encoder.Encoder.head at run
    simp [state, Http1Bridge.Encoder.refuse_eq] at run

end Http1EngineRuns
