import DhcpEngine.Effect.Client.CodesHas
import DhcpEngine.Effect.Server.Budget.CodeCost
import DhcpEngine.Effect.Server.Budget.ClassesLongest
import DhcpEngine.Effect.Server.Budget.ClientsLongest
import DhcpEngine.Effect.Server.Budget.ConfiguredBroadcastsLegal
import DhcpEngine.Effect.Server.Budget.CountAll
import DhcpEngine.Effect.Server.Budget.DefaultBroadcastLegal
import DhcpEngine.Effect.Server.Budget.DefaultLongest
import DhcpEngine.Effect.Server.Budget.ExplicitLongest
import DhcpEngine.Effect.Server.Budget.IllegalBroadcast
import DhcpEngine.Effect.Server.Budget.ReplyBytes
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Budget.SubnetsLongest
import DhcpEngine.Effect.Server.Config.ClassesSound
import DhcpEngine.Effect.Server.Config.ClientsSound
import DhcpEngine.Effect.Server.Config.ExplicitSound
import DhcpEngine.Effect.Server.Config.Leasing
import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Config.OverlapsLater
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.Sound
import DhcpEngine.Effect.Server.Config.SubnetsSound
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Top.Server.Sample

/-! # What the server keeps of `sample` passes `config::sound` -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerCheck

/-- The settings of `sample` that are no lists, as the server keeps them. -/
def rules : server.config.Rules where
  recognized := Codes.NONE
  host := settings.host
  default_lease := .Seconds 3600#u32
  maximum_lease := .Seconds 86400#u32
  honors_requested_lease := true
  offer_hold_ms := 60000#u64
  decline_probation_s := none
  unicasts_unconfigured := true
  boot_server := 0#u32
  server_name := { start := 0#usize, length := 0#usize }
  boot_file := { start := 0#usize, length := 0#usize }
  client_id_bytes := 64#usize
  clients_per_hardware := 1#usize
  several_vendor_items := true

/-- The configuration of `sample`. -/
def config : server.config.Config where
  pools := Slice.from [poolRow] (by scalar_tac)
  values := Slice.new _
  explicit := Slice.new _
  clients := Slice.new _
  classes := Slice.new _
  subnets := Slice.new _
  rules := rules

theorem pools_val : config.pools.val = [poolRow] := Slice.from_val _ _

private theorem the_pool {i : Usize} (hi : i.val < config.pools.val.length) :
    config.pools.val[i.val] = poolRow := by
  simp [pools_val]

private theorem pool_run : server.config.pool_sound poolRow = ok (.Ok ()) := by
  simp +decide [server.config.pool_sound, DhcpEngineValues.host_address_spec,
    DhcpEngineValues.usable_spec, on_pool_eq]

private theorem pools_run : server.config.pools_sound config.pools = ok (.Ok ()) := by
  refine (pools_sound_scans _).passes fun i hi => ?_
  obtain ⟨o, later, first⟩ := overlaps_later_find config.pools i hi
  obtain ⟨o', leasing, first'⟩ := leasing_find config.pools poolRow.server_address
  have none_ : o = none := by
    cases first with
    | none => rfl
    | some lo hk =>
      rw [pools_val] at hk
      simp at hk
      omega
  have none_' : o' = none := by
    cases first' with
    | none => rfl
    | some lo hk hit =>
      simp +decide [the_pool hk, leases, poolRow] at hit
  simp [poolRefusal, the_pool hi, pool_run, later, leasing, none_, none_']

/-- The codes of an empty list. -/
private theorem recognized_run (code : U8) :
    Codes.has config.rules.recognized code = ok false := by
  have word (k : Nat) : ([0#u64, 0#u64, 0#u64, 0#u64][k]?).getD 0#u64 = 0#u64 := by
    rcases k with _ | _ | _ | _ | k <;> simp
  rw [DhcpServerHostReq.codes_has_spec]
  simp [DhcpServerView.codesHas, config, rules, Codes.NONE, word]

/-- With no lists, only the subnet mask of the pool (option 1) costs octets. -/
private theorem cost_run (code : U8) : ∃ x, server.budget.code_cost config code = ok x ∧
    x.val = if code.val = 1 then 6 else 0 := by
  obtain ⟨e, e_, ev⟩ := DhcpServerBudget.explicit_longest_eq config code (by simp [config])
  obtain ⟨c, c_, cv⟩ := DhcpServerBudget.clients_longest_eq config code (by simp [config])
  obtain ⟨l, l_, lv⟩ := DhcpServerBudget.classes_longest_eq config code (by simp [config])
  obtain ⟨s, s_, sv⟩ := DhcpServerBudget.subnets_longest_eq config code (by simp [config])
  have d_ : server.budget.default_longest config code = ok 0#usize :=
    (DhcpServerBudget.default_longest_effect config code _).2 (.unrecognized (recognized_run code))
  simp [config, DhcpServerBudget.longestOf] at ev cv lv sv
  obtain ⟨x, run, xv⟩ := DhcpServerBudget.code_cost_eq config code e c l s 0#usize e_ c_ l_ s_ d_
    (by omega) (by omega) (by omega) (by rw [sv]; split <;> omega) (by simp)
  refine ⟨x, run, ?_⟩
  rw [xv, ev, cv, lv, sv]
  by_cases one : code.val = 1
  · obtain rfl : code = 1#u8 := UScalar.eq_of_val_eq one
    rfl
  · have : code ≠ 1#u8 := fun h => one (by rw [h]; rfl)
    simp [DhcpServerBudget.costFrom, one, this]

private theorem budget_run : server.budget.fits config = ok (.Ok ()) := by
  obtain ⟨n, bytes, size⟩ := DhcpServerBudget.reply_bytes_eq config
    (fun n => if n = 1 then 6 else 0) cost_run (fun _ _ => by split <;> omega)
    (by simp [config, rules])
  rw [show DhcpServerBudget.sumFrom (fun n => if n = 1 then 6 else 0) 1 = 6 by
    decide +kernel] at size
  have legal : server.budget.illegal_broadcast config = ok none := by
    refine (DhcpServerBudget.illegal_broadcast_scans config).passes fun i hi => ?_
    have none_ : DhcpServerBudget.countOf config i 28#u8 = 0 := by
      simp [DhcpServerBudget.countOf, config]
    obtain ⟨n, count, nv⟩ := DhcpServerBudget.count_all_eq config i 28#u8
      (by rw [none_]; scalar_tac)
    have configured := (DhcpServerBudget.configured_broadcasts_legal_true config i).2
      ⟨n, count, fun u hu => by omega⟩
    have default_ := (DhcpServerBudget.default_broadcast_legal_true config i).2
      ⟨false, recognized_run _, by simp⟩
    simp [DhcpServerBudget.poolBroadcasts, configured, default_]
  have short : n.val ≤ server.budget.REPLY_BYTES_MAX.val := by
    rw [REPLY_BYTES_MAX_val, size]
    simp [config, rules]
  simp [server.budget.fits, bytes, short, legal]

theorem sound_run : server.config.sound config = ok (.Ok ()) :=
  (sound_true config).2 {
    pools := pools_run
    explicit := (explicit_sound_scans _).passes fun i hi => by simp [config] at hi
    clients := (clients_sound_scans _).passes fun i hi => by simp [config] at hi
    classes := (classes_sound_scans _).passes fun i hi => by simp [config] at hi
    subnets := (subnets_sound_scans _).passes fun i hi => by simp [config] at hi
    fits := budget_run }

end DhcpServerCheck
