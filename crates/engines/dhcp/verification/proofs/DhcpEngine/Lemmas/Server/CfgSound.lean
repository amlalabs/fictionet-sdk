import DhcpEngine.Effect.Server.Config.ClassesSound
import DhcpEngine.Effect.Server.Config.ClientsSound
import DhcpEngine.Effect.Server.Config.ExplicitSound
import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Config.OverlapsLater
import DhcpEngine.Effect.Server.Config.ParamSound
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.RowSound
import DhcpEngine.Effect.Server.Config.Sound
import DhcpEngine.Effect.Server.Config.SubnetsSound
import DhcpEngine.Effect.Server.Setup.Keep
import DhcpEngine.Effect.Server.Setup.Layout
import DhcpEngine.Effect.Server.Setup.Pool
import DhcpEngine.Effect.Server.Setup.Rules
import DhcpEngine.Lemmas.Server.CfgOk

/-! # The configuration that the builder makes is sound

`cfgOk_of`: a configuration with the lists and the rules of the program's settings
(`KeptRows`, `RulesOf`) that `config::sound` takes is `CfgOk`. `cfgRows_of` says it of the rows,
which are checked before the replies. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect DhcpServerView DhcpServerReplyCfg
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerSetup

/-- A row kept is the row of a setting. -/
theorem setting_of {T K : Type} {R : T → K → Prop} {list : List T} {rows : List K}
    (kept : List.Forall₂ R list rows) {r : K} (mem : r ∈ rows) : ∃ t ∈ list, R t r := by
  induction kept with
  | nil => cases mem
  | cons row _ ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, row⟩
    · obtain ⟨t, inside, row⟩ := ih mem
      exact ⟨t, List.mem_cons_of_mem _ inside, row⟩

/-- What holds of a row at every index holds of every row. -/
private theorem of_mem {T : Type} {s : Slice T} {P : T → Prop}
    (all : ∀ (i : Usize) (hi : i.val < s.val.length), P s.val[i.val]) : ∀ x ∈ s.val, P x := by
  intro x mem
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem mem
  obtain ⟨i, rfl⟩ := usize_of s k hk
  exact all i hk

private theorem poolOk_of {p : server.setup.Pool} {r : server.config.PoolRow} (row : RowOf p r)
    (sound : server.config.pool_sound r = ok (.Ok ())) : PoolOk r := by
  cases pool_sound_run sound with
  | sound host order firstOn lastOn firstUsable lastUsable =>
  rw [DhcpEngineValues.host_address_spec] at host
  rw [on_pool_eq, ok.injEq, decide_eq_true_iff] at firstOn lastOn
  rw [DhcpEngineValues.usable_spec] at firstUsable lastUsable
  obtain ⟨octets, -, network⟩ := row.network
  have few {time : Option LeaseTime} {t : Option Duration} (same :
      Option.Rel DhcpEffect.Says time t)
      (n : U32) (is : t = some (.Seconds n)) : n.val < 4294967295 := by
    subst is
    cases same with
    | @some time _ told =>
      cases time with
      | Ends => exact told.2
      | NoEnd => exact told.elim
  exact {
    order
    mask := ⟨_, Nat.sub_le _ _, row.mask⟩
    network := by
      rw [← firstOn]
      exact UScalar.eq_of_val_eq (by simp only [UScalar.val_and, Nat.and_assoc, Nat.and_self])
    server := ok_inj host
    first := firstOn
    last := lastOn
    firstUsable := ok_inj firstUsable
    lastUsable := ok_inj lastUsable
    renewal := few row.renewal
    rebinding := few row.rebinding }

private theorem paramOk_of {c : server.config.Config} {code : U8} {x : List U8}
    {sp : server.config.Span} (kept : Kept c.values x sp)
    (sound : server.config.param_sound c code sp = ok (.Ok ())) : ParamOk c code sp := by
  cases param_sound_run sound with
  | sound s config short octets valid vendor =>
  rw [DhcpEngineValues.configuration_code_spec, ok.injEq, Bool.and_eq_true,
    Bool.and_eq_true] at config
  exact {
    config := config.1.1
    not58 := by rintro rfl; exact absurd config.1.2 (by decide)
    not59 := by rintro rfl; exact absurd config.2 (by decide)
    inside := kept.inside
    len := short
    valid := fun s' h => by cases ok_inj (octets.symm.trans h); exact valid
    vendor := fun s' h => by cases ok_inj (octets.symm.trans h); exact vendor }

private theorem textOk_of {values x : Slice U8} {sp : server.config.Span} {most : Nat}
    (kept : Kept values x.val sp) (text : Text x most) (size : sp.length.val = x.val.length) :
    TextOk values sp most where
  inside := kept.inside
  short := size ▸ text.short
  text := by rw [kept.octets]; exact text.text

theorem cfgRows_of {s : server.setup.Settings} {c : server.config.Config} (rows : KeptRows s c)
    (rules : RulesOf s c.rules) (sound : RowsRun c) : CfgRows c := by
  have pool : ∀ (i : Usize) (hi : i.val < c.pools.val.length), poolRefusal c.pools i hi = ok none :=
    (pools_sound_scans c.pools).passed sound.pools fun i hi h => by
      unfold poolRefusal at h
      obtain ⟨r, -, h⟩ := bind_ok_iff.1 h
      cases r with
      | Err => simp at h
      | Ok =>
        obtain ⟨_ | _, -, h⟩ := bind_ok_iff.1 h
        · obtain ⟨_ | _, -, h⟩ := bind_ok_iff.1 h <;> simp at h
        · simp at h
  have pool_ : ∀ (i : Usize) (hi : i.val < c.pools.val.length),
      server.config.pool_sound c.pools.val[i.val] = ok (.Ok ()) ∧
        server.config.overlaps_later c.pools i = ok none := by
    intro i hi
    have h := pool i hi
    unfold poolRefusal at h
    obtain ⟨r, first, h⟩ := bind_ok_iff.1 h
    cases r with
    | Err => simp at h
    | Ok =>
      obtain ⟨_ | _, later, h⟩ := bind_ok_iff.1 h
      · exact ⟨first, later⟩
      · simp at h
  exact {
    pools := fun p mem => by
      obtain ⟨q, -, row⟩ := setting_of rows.pools mem
      exact poolOk_of (row_ok row) (of_mem (P := fun p => server.config.pool_sound p = ok (.Ok ()))
        (fun i hi => (pool_ i hi).1) p mem)
    disjoint := fun i j hi hj lt => by
      obtain ⟨u, rfl⟩ := usize_of c.pools i hi
      obtain ⟨r, run, first⟩ := overlaps_later_find c.pools u hi
      cases ok_inj (run.symm.trans (pool_ u hi).2)
      cases first with
      | none miss =>
        have := miss j hj lt
        simpa [overlapping, DhcpServerReplyCfg.Disjoint] using this
    explicit := fun r mem => by
      obtain ⟨p, -, row⟩ := setting_of rows.explicit mem
      exact paramOk_of row.value (of_mem
        (P := fun r => server.config.param_sound c r.code r.value = ok (.Ok ()))
        (fun i hi => refusal_none.1
        ((explicit_sound_scans c).passed sound.explicit (fun i hi h => by
          obtain ⟨_, -, h⟩ := refusal_some.1 h; cases h) i hi)) r mem)
    clients := fun r mem => by
      obtain ⟨p, -, row⟩ := setting_of rows.clients mem
      have := of_mem (P := fun r => server.config.client_sound c r = ok (.Ok ()))
        (fun i hi => refusal_none.1
        ((clients_sound_scans c).passed sound.clients (fun i hi h => by
          obtain ⟨_, -, h⟩ := refusal_some.1 h; cases h) i hi)) r mem
      cases client_sound_run this with
      | param pool h =>
        refine ⟨pool, ?_, paramOk_of row.value h⟩
        have key := row.key
        cases client : p.client <;> rw [client] at key
        · exact key.2.inside
        · exact key.2.2.inside
    classes := fun r mem => by
      obtain ⟨p, -, row⟩ := setting_of rows.classes mem
      have := of_mem (P := fun r => server.config.class_sound c r = ok (.Ok ()))
        (fun i hi => refusal_none.1
        ((classes_sound_scans c).passed sound.classes (fun i hi h => by
          obtain ⟨_, -, h⟩ := refusal_some.1 h; cases h) i hi)) r mem
      cases class_sound_run this with
      | param defined h => exact ⟨row.class_.inside, defined, paramOk_of row.value h⟩
    subnets := fun r mem => by
      obtain ⟨p, -, row⟩ := setting_of rows.subnets mem
      have := of_mem (P := fun r => server.config.subnet_sound c r = ok (.Ok ()))
        (fun i hi => refusal_none.1
        ((subnets_sound_scans c).passed sound.subnets (fun i hi h => by
          obtain ⟨_, -, h⟩ := refusal_some.1 h; cases h) i hi)) r mem
      cases subnet_sound_run this with
      | param pool h => exact ⟨pool, paramOk_of row.value h⟩
    rules := {
      defaultLease := rules.default_ok
      maximumLease := rules.maximum_ok
      leaseOrder := rules.order
      offerHold := rules.offer_hold.1
      probation := fun n is => by have := rules.probation_most n is; omega
      clientIdBytes := rules.client_id_most
      keepalive := rules.keepalive
      sname := textOk_of (rows.sname _ rules.name_start rules.name_length) rules.server_name
        rules.name_length
      file := textOk_of (rows.file _ rules.file_start rules.file_length) rules.boot_file
        rules.file_length } }

theorem cfgOk_of {s : server.setup.Settings} {c : server.config.Config} (rows : KeptRows s c)
    (rules : RulesOf s c.rules) (sound : SoundRun c) : CfgOk c :=
  ⟨cfgRows_of rows rules sound.toRowsRun, sound.fits⟩

/-- The pools kept lease as many addresses as the pools of the settings. -/
theorem poolCount_kept {s : server.setup.Settings} {config : server.config.Config}
    (rows : KeptRows s config) : poolCount config.pools.val = leasedCount s.pools.val := by
  have same : ∀ {list : List server.setup.Pool} {out : List server.config.PoolRow},
      List.Forall₂ (fun p r => server.setup.Pool.row p = ok (.Ok r)) list out →
      out.map (fun p => p.last.val + 1 - p.first.val) =
        list.map (fun p => (num p.last).val + 1 - (num p.first).val) := by
    intro list out kept
    induction kept with
    | nil => rfl
    | cons row _ ih =>
      have row := row_ok row
      rw [List.map_cons, List.map_cons, ih, row.last, row.first]
  rw [poolCount, leasedCount, same rows.pools]

end DhcpServerSetup
