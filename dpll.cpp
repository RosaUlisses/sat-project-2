#include <list>
#include <stack>
#include <queue>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <bits/stdc++.h>


using std::list;
using std::stack;
using std::queue;
using std::string;
using std::fstream;
using std::vector;


class callStackTuple
{
    
public:
    int id;
    char status;
};

class variable
{
public:
    int id;
    list<int> posOccurences;
    list<int> negOccurences;
    int value;
};
 
class clause
{
public:
    int id;
    int sat;
    list<int> vars;
    list<int> active;
};

bool contains(list<int> l, int n) {
    for(int i : l) {
        if(i == n) {
            return true;
        }
    }
    return false;
}

void unitPropergate(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack, queue<clause> &propergationQueue) {
    for(clause c : clauses) {
        if(c.sat == 0 && c.active.size() == 1) {
            propergationQueue.push(c);
            }
        
        }
    while(!propergationQueue.empty()) {
            clause c = propergationQueue.front();
            int var = c.active.front();
            int value = var > 0 ? 1 : 0;
            int id = var > 0 ? var : -var;
            callStackTuple t;
            t.id = id;  
            t.status = 'f';
            callStack.push(t);
            for (variable &v : variables) {
                if (v.id == id) {
                    v.value = value;
                    break;
                }
            }
            for (clause &c : clauses) {
                if (value == 1) {
                   if (contains(c.vars, var)) {
                        c.sat = id;
                    } else if (contains(c.vars, -var)) {
                        c.active.remove(-var);
                        if (c.sat == 0 && c.active.size() == 1) {
                            propergationQueue.push(c);
                        }
                    }
                } else {
                    if (contains(c.vars, -var)) {
                        c.sat = id;
                    } else if (contains(c.vars, var)) {
                        c.active.remove(var);
                        if (c.sat == 0 && c.active.size() == 1) {
                            propergationQueue.push(c);
                        }
                    }
                }
            
        }
        propergationQueue.pop();
    }
};

void backtrack(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack) {
    while(!callStack.empty() && callStack.top().status == 'f') {
       callStackTuple t = callStack.top(); 
       for (variable &v : variables) {
        if (v.id == t.id) {
            v.value = -1;
            break;
        }
      }
      for (clause &c : clauses) {
        if (c.sat == t.id) {
            c.sat = 0;
        }
        if (contains(c.vars, t.id)) {
            c.active.push_back(t.id);
        } else if (contains(c.vars, -t.id)) {
            c.active.push_back(-t.id);
        }
    }
    callStack.pop();

    }
    if(!callStack.empty() && callStack.top().status == 'b') {
        callStackTuple t = callStack.top();
        int id = t.id;
        callStack.pop();
        for (variable &v : variables) {
            if (v.id == t.id) {
                if (v.value == 1) {
                    v.value = 0;
                    for (int &c : v.posOccurences) {
                        for (clause &cl : clauses) {
                            if (cl.id == c) {
                                cl.sat = 0;
                                cl.active.remove(-v.id);
                            }
                        }
                    }
                    for (int &c : v.negOccurences) {
                        for (clause &cl : clauses){
                            if (cl.id == c) {
                                cl.sat =v.id;
                            }
                        }                    }
                } else if (v.value == 0) {
                    v.value = 1;
                    for (int &c : v.negOccurences) {
                        for (clause &cl : clauses) {
                            if (cl.id == c) {
                                cl.sat = 0;
                                cl.active.remove(v.id);
                            }
                        }
                    }
                    for (int &c : v.posOccurences) {
                        for (clause &cl : clauses){
                            if (cl.id == c) {
                                cl.sat = -v.id;
                            }
                        }
                    }
                }
            break;
            }
        }
    callStackTuple t2 = {id, 'f'};
    callStack.push(t2);
    }
}

void tryAssign(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack) {
    for (variable &v : variables) {
        if (v.value == -1) {
            callStackTuple t = {v.id, 'b'};
            callStack.push(t);
            v.value = 1;
            for (int &c : v.posOccurences) {
                for (clause &cl : clauses) {
                    if (cl.id == c) {
                        cl.sat = v.id;
                    }
                }
            }
            for (int &c : v.negOccurences) {
                for (clause &cl : clauses){
                    if (cl.id == c) {
                        cl.active.remove(-v.id);
                    }
                }
            }
            break;
        }
    }
}

string dpll(list<clause> &clauses, list<variable> &variables, stack<callStackTuple> &callStack) {
    queue<clause> propergationQueue;
    unitPropergate(clauses, variables, callStack, propergationQueue);
    tryAssign(clauses, variables, callStack);
    for (clause c : clauses) {
            if (c.sat == 0 && c.active.size() == 0) {
                backtrack(clauses, variables, callStack);
                break;
            }
        }
    while(!callStack.empty()) {
      bool satisfiable = true;
      unitPropergate(clauses, variables, callStack, propergationQueue); 
      tryAssign(clauses, variables, callStack);
      for (clause c : clauses) {
            if (c.sat == 0 && c.active.size() == 0) {
                backtrack(clauses, variables, callStack);
                break;
            }
        }
      unitPropergate(clauses, variables, callStack, propergationQueue);
      for (clause c : clauses) {
            if (c.sat == 0) {
                satisfiable = false;
                break;
            }
        }
      if(satisfiable) {
            return "SAT";
        }
    }
   return "UNSAT";
}


int main(int argc, char *argv[]) {
    list<variable> variables;
    list<clause> clauses;
    if (argc < 2) {
        std::cout << "Please provide a CNF file as an argument." << std::endl;
        return 1;
    }
    std::ifstream cnf(argv[1]);
    if (!cnf.is_open()) {
        std::cout << "Could not open the file: " << argv[1] << std::endl;
        return 1;
    }
    std::ostringstream buffer;
    buffer << cnf.rdbuf();
    string cnfContent = buffer.str();
    cnf.close();
    vector<string> contentSplit;
    int start, end;
    char delimiter = ' ';
    while ((start = cnfContent.find_first_not_of(delimiter, end)) != string::npos) {
        end = cnfContent.find(delimiter, start);
        contentSplit.push_back(cnfContent.substr(start, end - start));
    }
    int clauseCount = 0;
    int variableCount = 0;
    int clausesStartIndex = 0;
    for (int i = 0; i < contentSplit.size(); i++) {
        if (contentSplit[i] == "p") {
            clauseCount = std::stoi(contentSplit[i + 3]);
            variableCount = std::stoi(contentSplit[i + 2]);
            clausesStartIndex = i + 4;  
            break;
        }
    }
    for (int i = 1; i <= variableCount; i++) {
        variable v;
        v.id = i;
        v.value = -1;
        v.posOccurences = list<int>();
        v.negOccurences = list<int>();
        variables.push_back(v);
    }
    vector<string> clauseStrings(contentSplit.begin() + clausesStartIndex, contentSplit.end());
    int j = 0;
    for (int i = 0; i < clauseCount; i++) {
        clause c;
        c.id = i + 1;
        c.sat = 0;
        c.vars = list<int>();
        c.active = list<int>();
        while (j < clauseStrings.size()) {
            int var = std::stoi(clauseStrings[j]);
            if (var == 0) {
                j++;
                break;
            }
            c.vars.push_back(var);
            c.active.push_back(var);
            for (variable &v : variables) {
                if (v.id == std::abs(var)) {
                    if (var > 0) {
                        v.posOccurences.push_back(c.id);
                    } else {
                        v.negOccurences.push_back(c.id);
                    }
                    break;
                }
            }
            j++;
        }
        clauses.push_back(c);
    }
    stack<callStackTuple> callStack;
    string result = dpll(clauses, variables, callStack);
    if (result == "UNSAT") {
        std::cout << "UNSAT" << std::endl;
    } else {
        std::cout << "SAT" << std::endl;
        list<int> assignments = list<int>();
        for (variable v : variables) {
            if (v.value == 0) {
                assignments.push_back(-v.id);
            } else {
                assignments.push_back(v.id);
            }
        }
        for (int a : assignments) {
            std::cout << a << " ";
        }
        std::cout << std::endl;
    }
    return 0;
}