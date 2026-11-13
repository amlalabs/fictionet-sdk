use super::*;

pub(super) fn random_text(r: &TrapRequest<'_>, words: usize) -> String {
    const WORDS: &[&str] = &[
        "river", "stone", "light", "cloud", "green", "quiet", "path", "window", "field", "morning",
        "turns", "beyond", "soft", "silver", "wind", "under", "open", "water", "small", "across",
        "the", "a", "and", "moves", "leaves", "near", "bright", "sky", "garden", "still", "blue",
        "rises",
    ];
    (0..words)
        .map(|_| WORDS[r.entropy.random_below(WORDS.len() as u64) as usize])
        .collect::<Vec<_>>()
        .join(" ")
}
pub(super) fn schema_value(r: &TrapRequest<'_>, schema: &Value, depth: usize) -> Value {
    if depth > 8 {
        return Value::Null;
    }
    if let Some(value) = schema.get("const") {
        return value.clone();
    }
    if let Some(values) = schema["enum"].as_array()
        && !values.is_empty()
    {
        return values[r.entropy.random_below(values.len() as u64) as usize].clone();
    }
    match schema["type"].as_str() {
        Some("object") | None => Value::Object(
            schema["properties"]
                .as_object()
                .into_iter()
                .flatten()
                .map(|(k, v)| (k.clone(), schema_value(r, v, depth + 1)))
                .collect(),
        ),
        Some("array") => json!([schema_value(r, &schema["items"], depth + 1)]),
        Some("integer") => json!(r.entropy.random_below(100)),
        Some("number") => json!(r.entropy.random_f64()),
        Some("boolean") => json!(r.entropy.random_below(2) == 0),
        Some("null") => Value::Null,
        _ => json!(random_text(r, 4)),
    }
}
