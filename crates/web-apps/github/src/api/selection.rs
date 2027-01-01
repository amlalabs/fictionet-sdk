//! Read the selection sets in CLI queries. Arguments come from variables.
//! The CLI rejects extra fields in mutation results.

use crate::Error;
use alloc::{collections::BTreeMap, vec::Vec};
use serde_json::{Value, json};

const INVALID: Error = Error::Invalid("Invalid GraphQL document");

enum Field<'a> {
    Name(&'a str, &'a str, Vec<Self>),
    Inline(&'a str, Vec<Self>),
    Fragment(&'a str),
}

pub(super) struct Selection<'a> {
    pub(super) mutation: Option<&'a str>,
    fields: Vec<Field<'a>>,
    fragments: BTreeMap<&'a str, Vec<Field<'a>>>,
}

impl<'a> Selection<'a> {
    pub(super) fn parse(query: &'a str) -> Result<Self, Error> {
        let mut tokens = lex(query)?;
        tokens.reverse();
        let mut result = Self {
            mutation: None,
            fields: Vec::new(),
            fragments: BTreeMap::new(),
        };
        while let Some(token) = tokens.last() {
            if *token == "fragment" {
                tokens.pop();
                let name = tokens.pop().ok_or(INVALID)?;
                if tokens.pop() != Some("on") {
                    return Err(INVALID);
                }
                tokens.pop();
                result.fragments.insert(name, fields(&mut tokens, 0)?);
            } else {
                if !result.fields.is_empty() {
                    return Err(INVALID);
                }
                let mutation = *token == "mutation";
                if matches!(token, &"mutation" | &"query") {
                    tokens.pop();
                    if tokens.last() != Some(&"{") {
                        tokens.pop();
                    }
                }
                result.fields = fields(&mut tokens, 0)?;
                if mutation {
                    let [Field::Name(_, key, _)] = result.fields.as_slice() else {
                        return Err(INVALID);
                    };
                    result.mutation = Some(key);
                }
            }
        }
        if result.fields.is_empty() {
            return Err(INVALID);
        }
        result.validate(&result.fields, 0, &mut 10000)?;
        Ok(result)
    }

    // Check fragment references and bound expansion before executing a mutation.
    fn validate(
        &self,
        fields: &[Field<'_>],
        depth: usize,
        remaining: &mut usize,
    ) -> Result<(), Error> {
        if depth > 32 {
            return Err(INVALID);
        }
        *remaining = remaining.checked_sub(fields.len()).ok_or(INVALID)?;
        for field in fields {
            let children = match field {
                Field::Fragment(name) => self.fragments.get(name).ok_or(INVALID)?,
                Field::Name(_, _, fields) | Field::Inline(_, fields) => fields,
            };
            if !children.is_empty() {
                self.validate(children, depth + 1, remaining)?;
            }
        }
        Ok(())
    }

    pub(super) fn select(&self, value: &Value) -> Value {
        self.project(value, &self.fields, 0)
    }

    fn project(&self, value: &Value, fields: &[Field<'_>], depth: u8) -> Value {
        if depth > 48 {
            return Value::Null;
        }
        if fields.is_empty() || value.is_null() {
            return value.clone();
        }
        if let Some(items) = value.as_array() {
            return items
                .iter()
                .map(|item| self.project(item, fields, depth + 1))
                .collect();
        }
        let mut out = json!({});
        for field in fields {
            let nested = match field {
                Field::Name(alias, key, children) => {
                    let source = value.get(*key).unwrap_or_else(|| &value[*alias]);
                    out[*alias] = self.project(source, children, depth + 1);
                    continue;
                }
                Field::Inline(kind, fields) if value["__typename"] == *kind => fields,
                Field::Inline(..) => continue,
                Field::Fragment(name) => {
                    let Some(fields) = self.fragments.get(name) else {
                        continue;
                    };
                    fields
                }
            };
            if let Value::Object(values) = self.project(value, nested, depth + 1)
                && let Some(map) = out.as_object_mut()
            {
                map.extend(values);
            }
        }
        out
    }
}

fn fields<'a>(tokens: &mut Vec<&'a str>, depth: u8) -> Result<Vec<Field<'a>>, Error> {
    if depth > 32 || tokens.pop() != Some("{") {
        return Err(INVALID);
    }
    let mut result = Vec::new();
    while let Some(name) = tokens.pop() {
        match name {
            "}" => return Ok(result),
            "..." => match tokens.pop().ok_or(INVALID)? {
                "on" => {
                    let kind = tokens.pop().ok_or(INVALID)?;
                    result.push(Field::Inline(kind, fields(tokens, depth + 1)?));
                }
                fragment => result.push(Field::Fragment(fragment)),
            },
            _ => {
                let key = if tokens.last() == Some(&":") {
                    tokens.pop();
                    tokens.pop().ok_or(INVALID)?
                } else {
                    name
                };
                let children = if tokens.last() == Some(&"{") {
                    fields(tokens, depth + 1)?
                } else {
                    Vec::new()
                };
                result.push(Field::Name(name, key, children));
            }
        }
    }
    Err(INVALID)
}

fn lex(mut text: &str) -> Result<Vec<&str>, Error> {
    let mut result = Vec::new();
    let mut level = 0usize;
    while !text.is_empty() {
        let byte = text.as_bytes()[0];
        let n = match byte {
            b'(' => {
                level += 1;
                1
            }
            b')' => {
                level = level.checked_sub(1).ok_or(INVALID)?;
                1
            }
            b'"' => {
                let mut escape = false;
                let mut end = None;
                for (i, c) in text.bytes().enumerate().skip(1) {
                    if !escape && c == b'"' {
                        end = Some(i + 1);
                        break;
                    }
                    escape = c == b'\\' && !escape;
                }
                end.ok_or(INVALID)?
            }
            b'#' => text.find('\n').unwrap_or(text.len()),
            _ if level > 0 => text.chars().next().ok_or(INVALID)?.len_utf8(),
            b',' | b' ' | b'\r' | b'\n' | b'\t' => 1,
            _ => {
                let n = if text.starts_with("...") {
                    3
                } else if matches!(byte, b'{' | b'}' | b':') {
                    1
                } else {
                    text.bytes()
                        .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
                        .count()
                };
                if n == 0 {
                    return Err(INVALID);
                }
                result.push(&text[..n]);
                n
            }
        };
        text = &text[n..];
    }
    if level != 0 {
        return Err(INVALID);
    }
    Ok(result)
}
