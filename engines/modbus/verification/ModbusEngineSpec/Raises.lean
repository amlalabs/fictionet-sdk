import ModbusEngineSpec.Application

/-! # A server's exception codes are the ones a client reads

Every exception a server gives for a request it decoded is a code of
`Modbus.Request.raises`: one of its function's Error row ([APP] 6.1-6.21),
or one of the codes that [APP] 7 and [TCP] 4.4.2.2 give to any request (06,
0A, 0B), to the file functions (08) or to a programming command (05). The
reader of responses (`Modbus.decodeResponse`) checks the same predicate, so
it refuses no exception response that `Modbus.ServerStep` can give.
-/

namespace Modbus

/-- Every Error row lists 01 ([APP] 6.1-6.21). -/
theorem illegalFunction_mem (fc : Nat) :
    ExceptionCode.illegalFunction ∈ functionExceptions fc := by
  unfold functionExceptions
  split <;> simp

/-- Every Error row lists 04 ([APP] 6.1-6.21). -/
theorem serverDeviceFailure_mem (fc : Nat) :
    ExceptionCode.serverDeviceFailure ∈ functionExceptions fc := by
  unfold functionExceptions
  split <;> simp

theorem Request.raises_illegalFunction (req : Request) :
    req.raises .illegalFunction = true := by
  simp [Request.raises, exceptionAllowed, illegalFunction_mem]

theorem Request.raises_serverDeviceFailure (req : Request) :
    req.raises .serverDeviceFailure = true := by
  simp [Request.raises, exceptionAllowed, serverDeviceFailure_mem]

/-- A request that can fail its address check has 02 in its Error row. -/
theorem Request.raises_address (req : Request) (m : DataModel) (h : ¬AddressOk m req) :
    req.raises .illegalDataAddress = true := by
  cases req <;> first | rfl | exact absurd trivial h

/-- A request that can fail a stateful value check has 03 in its Error row. -/
theorem Request.raises_value (req : Request) (m : DataModel) (h : ¬ValueOk m req) :
    req.raises .illegalDataValue = true := by
  cases req <;> first | rfl | exact absurd trivial h

theorem ExecStep.raises {s s' : Server} {req : Request} {x : ExceptionCode}
    (h : ExecStep s req s' (.exception x)) : req.raises x = true := by
  unfold ExecStep at h
  cases req
  case other fc d =>
    obtain ⟨-, -, -, h⟩ := h
    cases x with
    | illegalFunction | illegalDataAddress | illegalDataValue | serverDeviceFailure =>
      exact h.1
    | acknowledge => exact h.2.1
    | serverDeviceBusy | gatewayPathUnavailable | gatewayTargetDeviceFailedToRespond => rfl
    | memoryParityError => exact False.elim h
  case canopenGeneralReference d =>
    obtain ⟨-, -, -, h⟩ := h
    cases x with
    | illegalFunction | illegalDataAddress | illegalDataValue | serverDeviceFailure =>
      exact h.1
    | acknowledge => exact h.2.1
    | serverDeviceBusy | gatewayPathUnavailable | gatewayTargetDeviceFailedToRespond => rfl
    | memoryParityError => exact False.elim h
  all_goals
    dsimp only at h
    rcases h with ⟨r, hr, -⟩ | ⟨-, hs, -⟩ | ⟨hx, -⟩ | ⟨hx, -⟩ | ⟨hf, hx, -⟩
    · cases hr
    · cases hs
    · cases hx; exact Request.raises_serverDeviceFailure _
    · cases hx; rfl
    · cases hx; exact hf

theorem RequestStep.raises {s s' : Server} {req : Request} {x : ExceptionCode}
    (h : RequestStep s req s' (.exception x)) : req.raises x = true := by
  rcases h with ⟨-, hx, -⟩ | ⟨-, ha, hx, -⟩ | ⟨-, -, hv, hx, -⟩ | ⟨-, -, -, he⟩
  · cases hx; exact req.raises_illegalFunction
  · cases hx; exact req.raises_address _ ha
  · cases hx; exact req.raises_value _ hv
  · exact he.raises

theorem RegularStep.raises {s s' : Server} {pdu : Bytes} {req : Request} {x : ExceptionCode}
    (hd : decodeRequest pdu = .ok req) (h : RegularStep s pdu s' (.exception x)) :
    req.raises x = true := by
  unfold RegularStep at h
  cases pdu with
  | nil => cases h.1
  | cons fcb d =>
    dsimp only at h
    split_ifs at h
    · cases h.1
    · obtain ⟨hx, -⟩ := h; cases hx; exact req.raises_illegalFunction
    · obtain ⟨hx, -⟩ := h; cases hx; exact req.raises_illegalFunction
    · obtain ⟨hx, -⟩ := h; cases hx; exact req.raises_illegalFunction
    · simp only [hd] at h
      exact RequestStep.raises h

/-- The exception a server gives a request it decoded is one the request's
function may raise, so the client's reader takes it ([APP] 4.1, 6.1-6.21,
7; [TCP] 4.4.1.3, 4.4.2.2). -/
theorem ServerStep.raises {s s' : Server} {pdu : Bytes} {req : Request} {x : ExceptionCode}
    (hd : decodeRequest pdu = .ok req) (h : ServerStep s pdu s' (.exception x)) :
    req.raises x = true := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := h
  split_ifs at h
  · unfold ListenOnlyStep at h
    cases h.1
  · cases h.1
    rfl
  · rcases h with ⟨-, -, -, hg, -⟩ | h
    · rcases hg with hg | hg <;> cases hg <;> rfl
    · exact RegularStep.raises hd h

#print axioms ServerStep.raises

end Modbus
