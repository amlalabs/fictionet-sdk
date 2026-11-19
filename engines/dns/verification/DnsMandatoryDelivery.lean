import DnsQueryExists
import DnsResponseQueue

namespace DnsEngine.Interface

theorem Obligations.queued_wire_writes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {o : Output} (hm : o ∈ (impl.view st).output)
    (hw : o.wire?.isSome = true) : ∃ out, Writes o out := by
  cases o with
  | query => exact h.queued_query_writes_exists hc hr hm
  | respond => exact (h.queued_response_writes hc hr hm).1
  | _ => cases hw

theorem Obligations.emitted_wire_writes {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {o : Output} (ho : (impl.step st i).1 = some o) (hw : o.wire?.isSome = true) :
    ∃ out, Writes o out := by
  cases o with
  | query => exact h.emitted_query_writes_exists hc hr hi ho
  | respond => exact (h.emitted_response_writes hc hr hi ho).1
  | _ => cases hw

theorem Obligations.queued_wire_written {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {o : Output} (hm : o ∈ (impl.view st).output)
    (hw : o.wire?.isSome = true) : ∃ wire, host.write o = some wire ∧ Sends o wire := by
  have hc := h.writeComplete o (h.queued_wire_writes hc hr hm hw)
  cases he : host.write o with
  | none => rw [he] at hc; cases hc
  | some wire => exact ⟨wire, rfl, h.writeSound o wire he⟩

/-- Every wire output produced on an admitted input is actually written.
There is no assumed encoding, packetization or write-existence premise. -/
theorem Obligations.write_required {σ : Type} {impl : Engine σ} {host : Host}
    (h : Obligations impl host) {cfg : Config} (hc : Admitted cfg) {st : σ}
    (hr : impl.Reachable cfg st) {i : Input} (hi : InputBelow cfg (impl.view st) i)
    {o : Output} (ho : (impl.step st i).1 = some o) (hw : o.wire?.isSome = true) :
    ∃ wire, host.write o = some wire ∧ Sends o wire := by
  have hc := h.writeComplete o (h.emitted_wire_writes hc hr hi ho hw)
  cases he : host.write o with
  | none => rw [he] at hc; cases hc
  | some wire => exact ⟨wire, rfl, h.writeSound o wire he⟩

#print axioms Obligations.queued_wire_writes
#print axioms Obligations.emitted_wire_writes
#print axioms Obligations.queued_wire_written
#print axioms Obligations.write_required

end DnsEngine.Interface
