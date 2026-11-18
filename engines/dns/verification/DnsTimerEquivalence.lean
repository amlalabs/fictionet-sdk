import DnsEngineSpec

/-!
# The DNS retry timeout and RTT cache before they used the shared definitions

`DnsEngine.RetryDelay` now states its inequality as the shared
`TimersSpec.Dns.TimeoutOk` (core's `timers-spec`, RFC 1035 section 7.2). The
prediction it is applied to stays the engine's own: the endpoint pair's
remembered value, or `Config.noHistory`.

`DnsEngine.recordRtt` now erases the pair's old row with the shared
`Admission.eraseKey` (core's `admission-spec`) under the new key function
`rttKey`. The new row still goes first and at most 1023 older rows stay; the
averaging is unchanged.

The definitions they had before are kept here, unchanged, under
`DnsEngine.Before`, with a proof that each equals its replacement on every
input. Nothing else imports this file.

What stays separate, and why:

* The half-and-half predictor in `recordRtt` is not TCP's or QUIC's
  estimator (`RttSpec`). RFC 1035 section 7.2 asks only for a prediction per
  server address and prescribes no smoothing formula, while RFC 6298 section
  2 and RFC 9002 section 5.3 fix weights, a variance term and their rounding.
  Nothing here replaces it.
* `TimersSpec.Dns.NoHistoryRttOk` and `MinIntervalOk` constrain the
  configuration (`Config.noHistory`, `Config.udpMinimum`); they are not
  definitions the engine repeated.

Bridges: `retryDelay_timeoutOk` (the engine's delay is the shared timeout
for the engine's prediction), `rtts_keys_nodup` (the cache keeps at most one
row per endpoint pair) and `rtts_length` (it keeps at most 1024 rows).
-/

namespace DnsEngine.Before

open DnsEngine
open Dns (Bytes Endpoint)

/-- `RetryDelay` as it was. -/
def RetryDelay (cfg : Config) (history : List (Endpoint × Endpoint × Nat))
    (localEndpoint remote : Endpoint) (delay : Nat) : Prop :=
  let prediction := (history.findSome? fun (l, r, value) =>
    if l.addr = localEndpoint.addr ∧ r = remote then some value else none).getD cfg.noHistory
  max cfg.udpMinimum ((3 * prediction + 1) / 2) ≤ delay ∧
    delay ≤ max cfg.udpMinimum (2 * prediction)

/-- `recordRtt` as it was. -/
def recordRtt (s : State) (p : Pending) (route : Route) : State :=
  match route with
  | .tcp _ => s
  | .udp l r =>
    match p.attempts.filter (fun a => a.route == route) with
    | [a] =>
      let sample := s.now - a.sent
      let old := s.rtts.findSome? fun (a, b, v) =>
        if a.addr = l.addr ∧ b = r then some v else none
      let mean := match old with | none => sample | some value => (value + sample) / 2
      { s with rtts := (l, r, mean) ::
          (s.rtts.filter (fun (a, b, _) => a.addr != l.addr || b != r)).take 1023 }
    | _ => s

end DnsEngine.Before

namespace DnsEngine.TimerEquivalence

open DnsEngine
open Dns (Bytes Endpoint)

theorem retryDelay_eq (cfg : Config) (history : List (Endpoint × Endpoint × Nat))
    (localEndpoint remote : Endpoint) (delay : Nat) :
    Before.RetryDelay cfg history localEndpoint remote delay =
      RetryDelay cfg history localEndpoint remote delay := rfl

/-- The shared erase by key is the filter `recordRtt` had. -/
theorem eraseKey_rttKey (rows : List (Endpoint × Endpoint × Nat)) (l r : Endpoint) :
    Admission.eraseKey rttKey (l.addr, r) rows =
      rows.filter (fun (a, b, _) => a.addr != l.addr || b != r) := by
  unfold Admission.eraseKey
  congr 1
  funext row
  obtain ⟨a, b, v⟩ := row
  apply Bool.eq_iff_iff.mpr
  simp only [rttKey, bne_iff_ne, ne_eq, Bool.or_eq_true, Prod.mk.injEq]
  by_cases ha : a.addr = l.addr <;> by_cases hb : b = r <;> simp [ha, hb]

theorem recordRtt_eq (s : State) (p : Pending) (route : Route) :
    Before.recordRtt s p route = recordRtt s p route := by
  unfold Before.recordRtt
  simp only [← eraseKey_rttKey]
  rfl

/-- Bridge to the shared timeout: the delay `RetryDelay` admits is exactly
the one `TimersSpec.Dns.TimeoutOk` admits for the engine's prediction. -/
theorem retryDelay_timeoutOk (cfg : Config) (history : List (Endpoint × Endpoint × Nat))
    (localEndpoint remote : Endpoint) (delay : Nat) :
    RetryDelay cfg history localEndpoint remote delay ↔
      TimersSpec.Dns.TimeoutOk cfg.udpMinimum
        ((history.findSome? fun (l, r, value) =>
          if l.addr = localEndpoint.addr ∧ r = remote then some value else none).getD
          cfg.noHistory) delay := Iff.rfl

/-- The prediction cache keeps at most one row per endpoint pair. -/
theorem rtts_keys_nodup (s : State) (p : Pending) (route : Route)
    (distinct : (s.rtts.map rttKey).Nodup) : ((recordRtt s p route).rtts.map rttKey).Nodup := by
  unfold recordRtt
  split
  · exact distinct
  · rename_i l r
    split
    · simp only [List.map_cons, List.nodup_cons]
      have erased := Admission.nodup_map_eraseKey rttKey rttKey (l.addr, r) distinct
      refine ⟨?_, erased.sublist ((List.take_sublist _ _).map rttKey)⟩
      intro member
      obtain ⟨row, inTake, same⟩ := List.mem_map.mp member
      exact Admission.key_ne_of_mem_eraseKey (List.mem_of_mem_take inTake) same
    · exact distinct

/-- The prediction cache keeps at most 1024 rows. -/
theorem rtts_length (s : State) (p : Pending) (route : Route) (bounded : s.rtts.length ≤ 1024) :
    (recordRtt s p route).rtts.length ≤ 1024 := by
  cases route with
  | tcp c => exact bounded
  | udp l r =>
    unfold recordRtt
    dsimp only
    generalize List.filter (fun a => a.route == Route.udp l r) p.attempts = attempts
    match attempts with
    | [] => exact bounded
    | [_] =>
      simp only [List.length_cons]
      have := List.length_take_le 1023 (Admission.eraseKey rttKey (l.addr, r) s.rtts)
      omega
    | _ :: _ :: _ => exact bounded

end DnsEngine.TimerEquivalence
