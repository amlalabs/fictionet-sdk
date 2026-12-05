import FictionetEngineDns
import DnsEngine.Effect.Table.Any

/-! # The row tests of `table`, the one place proofs read them

Each `Test` implementation of `table.rs` answers one row test. A test that
reads only the row answers a closed value here (`keyIs_test`, `ownedBy_test`,
…); a test that asks another function (`Endpoint::same`, `Route::is_tcp`,
`Address::is_of`) is stated with that call; a test over a lookup's
transmissions reads them with `table::any` (`Table.any_eq`). The instance
records (`….Insts.…`) answer their `test` method. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Table

variable {S A : Usize}

/-! ## `KeyIs`: the connection with this key -/

theorem keyIs_inst :
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test =
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test := rfl

theorem keyIs_test (self : table.KeyIs) (row : Connection) :
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test self row =
      ok (decide (row.key = self)) := rfl

/-! ## `ClientTo`: a connection this endpoint opened to this server -/

theorem clientTo_test (self : table.ClientTo) (row : Connection) :
    table.ClientTo.Insts.Fictionet_engine_dnsTableTestConnection.test self row =
      if row.client then Endpoint.same row.remote self else ok false := rfl

/-! ## `AddressOf`: the address of this endpoint -/

theorem addressOf_inst :
    table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test =
      table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test := rfl

theorem addressOf_test (self : table.AddressOf) (row : Address) :
    table.AddressOf.Insts.Fictionet_engine_dnsTableTestAddress.test self row =
      Address.is_of row self := rfl

/-! ## `Foreign`: an endpoint whose address is none of the first `count` -/

theorem foreign_inst (P : Usize) :
    (table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint P).test =
      table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test := rfl

/-- `Foreign`'s test, for an `Address::is_of` that answers `isOf` on the
unicast addresses it reads: no live unicast address is the row's. -/
theorem foreign_test {P : Usize} (self : table.Foreign P) (row : Endpoint)
    (isOf : Address → Bool)
    (h : ∀ a ∈ live self.unicast self.count, Address.is_of a row = ok (isOf a)) :
    table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test self row =
      ok (!(live self.unicast self.count).any isOf) := by
  unfold table.Foreign.Insts.Fictionet_engine_dnsTableTestEndpoint.test
  rw [any_eq _ _ _ _ isOf (fun a ha => h a ha), bind_ok]
  cases (live self.unicast self.count).any isOf <;> rfl

/-! ## `OnPort` and `PortIs`: an endpoint on this port, this port -/

theorem onPort_inst :
    table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test =
      table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test := rfl

theorem onPort_test (self : table.OnPort) (row : Endpoint) :
    table.OnPort.Insts.Fictionet_engine_dnsTableTestEndpoint.test self row =
      ok (decide (row.port = self)) := rfl

theorem portIs_inst :
    table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test =
      table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test := rfl

theorem portIs_test (self : table.PortIs) (row : U16) :
    table.PortIs.Insts.Fictionet_engine_dnsTableTestU16.test self row =
      ok (decide (row = self)) := rfl

/-! ## `OnTcp`: a transmission, or a lookup with one, on this connection -/

theorem onTcp_attempt_test (self : table.OnTcp) (row : Attempt) :
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestAttempt.test self row =
      Route.is_tcp row.route self := rfl

/-- `OnTcp`'s lookup test, for a `Route::is_tcp` that answers `isTcp` on the
lookup's live transmissions. -/
theorem onTcp_pending_test (self : table.OnTcp) (row : Pending S A) (isTcp : Attempt → Bool)
    (h : ∀ a ∈ live row.attempts row.attempt_count, Route.is_tcp a.route self = ok (isTcp a)) :
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any isTcp) := by
  unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ isTcp (fun a ha => h a ha)

/-! ## `FromPort` and `PortTaken`: a UDP transmission from this port -/

/-- A UDP transmission from local port `port`. -/
def fromPort (port : U16) (row : Attempt) : Bool :=
  match row.route with
  | .Udp l _ => decide (l.port = port)
  | .Tcp _ => false

theorem fromPort_test (self : table.FromPort) (row : Attempt) :
    table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test self row =
      ok (fromPort self row) := by
  unfold table.FromPort.Insts.Fictionet_engine_dnsTableTestAttempt.test fromPort
  split <;> (rename_i heq; rw [heq])

theorem portTaken_inst :
    (table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending S A).test =
      table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test := rfl

/-- `PortTaken`'s test: a live transmission of the lookup goes from the port. -/
theorem portTaken_test (self : table.PortTaken) (row : Pending S A) :
    table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any (fromPort self.port)) := by
  unfold table.PortTaken.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ _ (fun a _ => fromPort_test self.port a)

/-! ## `HandleIs`, `OwnedBy`, `QueryOf`: a lookup's row and outputs -/

theorem handleIs_test (self : table.HandleIs) (row : Pending S A) :
    table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok (decide (row.request.handle = self)) := rfl

/-- An output of the lookup with handle `handle`: its queries and its result. -/
def ownedBy (handle : U64) (row : Queued) : Bool :=
  match row with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false
  | .Failed h _ => decide (h = handle)

theorem ownedBy_inst :
    table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued.test =
      table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued.test := rfl

theorem ownedBy_test (self : table.OwnedBy) (row : Queued) :
    table.OwnedBy.Insts.Fictionet_engine_dnsTableTestQueued.test self row =
      ok (ownedBy self row) := by
  cases row <;> rfl

/-- A query of the lookup with handle `handle`. -/
def queryOf (handle : U64) (row : Queued) : Bool :=
  match row with
  | .Query h _ _ _ _ => decide (h = handle)
  | .Connect _ _ => false
  | .Close _ => false
  | .Failed _ _ => false

theorem queryOf_inst :
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test =
      table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test := rfl

theorem queryOf_test (self : table.QueryOf) (row : Queued) :
    table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued.test self row =
      ok (queryOf self row) := by
  cases row <;> rfl

/-! ## `Transmission`: a transmission, or a lookup with one, on this route with this ID -/

theorem transmission_attempt_test (self : table.Transmission) (row : Attempt) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test self row =
      if row.id != self.id then ok false else Route.same row.route self.route := rfl

theorem transmission_inst :
    (table.Transmission.Insts.Fictionet_engine_dnsTableTestPending S A).test =
      table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test := rfl

/-- `Transmission`'s lookup test, for an attempt test that answers `sameTx` on
the lookup's live transmissions. -/
theorem transmission_pending_test (self : table.Transmission) (row : Pending S A)
    (sameTx : Attempt → Bool)
    (h : ∀ a ∈ live row.attempts row.attempt_count,
      table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt.test self a = ok (sameTx a)) :
    table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test self row =
      ok ((live row.attempts row.attempt_count).any sameTx) := by
  unfold table.Transmission.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_eq _ _ _ _ sameTx h

/-! ## `Uses`: an output that writes on this connection -/

theorem uses_inst :
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test =
      table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test := rfl

theorem uses_test (self : table.Uses) (row : Queued) :
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test self row = Queued.uses row self := rfl

end DnsEffect.Table
